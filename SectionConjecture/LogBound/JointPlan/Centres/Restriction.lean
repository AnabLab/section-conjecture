import SectionConjecture.LogBound.JointPlan.Centres.Integral
import SectionConjecture.LogBound.MarkedWires.Diagonal

/-!
# Integral bases before reduction of the moving wires

Sections 14, 16 and 19, trmark 7–31 and Proof-Bands §7. First take
the saturated restriction in the ambient moving lattice, including any
added cold factors. On the restriction the joint projection to the
ordinary monomial columns and the duplicated coefficients is onto.
Choose a basis and split both maps over the integers before taking
any digit band.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires

variable {W : FI} {h d R : ℕ}

/-- The two integral operations on the moving block in the chosen marking.
Saturation means that the quotient lattice is torsion free. -/
structure Restriction (W : FI) (h d R : ℕ) where
  U : Submodule ℤ (W.α → ℤ)
  saturated : Module.IsTorsionFree ℤ ((W.α → ℤ) ⧸ U)
  read : U →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ)
  onto : Function.Surjective read

namespace Restriction

variable (a : Restriction W h d R)

open LinearMap

/-- Projection onto the saturated sublattice before adjoining the
duplicate block. The splitting is integral, including at two. -/
theorem retract : ∃ p : (W.α → ℤ) →ₗ[ℤ] a.U, ∀ x : a.U, p x.val = x := by
  let _ := a.saturated
  obtain ⟨s, hs⟩ := a.U.mkQ.exists_rightInverse_of_surjective
    (range_eq_top.mpr a.U.mkQ_surjective)
  let p := LinearMap.id - s.comp a.U.mkQ
  have hp (x) : p x ∈ a.U := by
    change x - s (a.U.mkQ x) ∈ a.U
    rw [← Submodule.Quotient.mk_eq_zero]
    change a.U.mkQ (x - s (a.U.mkQ x)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hs, id_apply, sub_self]
  refine ⟨p.codRestrict a.U hp, fun x => Subtype.ext ?_⟩
  change x.val - s (a.U.mkQ x.val) = x.val
  have h : a.U.mkQ x.val = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact x.property
  rw [h, map_zero, sub_zero]

/-- Index the kernel by an integral basis, independent of the level. -/
abbrev forgotten : FI := FI.of (Fin (Module.finrank ℤ a.read.ker))

/-- Lift the polynomial and coefficient coordinates jointly. In the
resulting basis the first summand is exactly the common kernel. -/
theorem split :
    ∃ e : (Source a.forgotten h d R → ℤ) ≃ₗ[ℤ] a.U,
      ∀ y j, a.read (e y) j = y (.inr j) := by
  obtain ⟨s, hs⟩ := a.read.exists_rightInverse_of_surjective (range_eq_top.mpr a.onto)
  have he (x) : a.read (s x) = x := LinearMap.congr_fun hs x
  let m := a.read.ker.subtype.coprod s
  have hm (x) : a.read (m x) = x.2 := by
    change a.read (x.1.val + s x.2) = x.2
    rw [map_add, mem_ker.mp x.1.property, he, zero_add]
  have hb : Function.Bijective m := by
    constructor
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      have h' : y = y' := (hm _).symm.trans ((congrArg a.read h).trans (hm _))
      subst y'
      change x.val + s y = x'.val + s y at h
      exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
    · intro x
      have hx : x - s (a.read x) ∈ a.read.ker := by
        rw [mem_ker, map_sub, he, sub_self]
      exact ⟨(⟨_, hx⟩, a.read x), sub_add_cancel _ _⟩
  let e := ((LinearEquiv.sumArrowLequivProdArrow a.forgotten.α
    (Request h d ⊕ Coeff h d R) ℤ ℤ).trans
    ((Module.finBasis ℤ a.read.ker).equivFun.symm.prodCongr
      (LinearEquiv.refl ℤ _))).trans (LinearEquiv.ofBijective m hb)
  refine ⟨e, fun y j => ?_⟩
  exact congrFun (hm ((Module.finBasis ℤ a.read.ker).equivFun.symm
    (fun i => y (.inl i)), fun i => y (.inr i))) j

/-- Keep the same splittings for the two markings and at every level. -/
structure Basis (a : Restriction W h d R) where
  retraction : (W.α → ℤ) →ₗ[ℤ] a.U
  left : ∀ x : a.U, retraction x.val = x
  lift : (Source a.forgotten h d R → ℤ) ≃ₗ[ℤ] a.U
  read : ∀ y j, a.read (lift y) j = y (.inr j)

theorem basis : Nonempty a.Basis := by
  obtain ⟨p, hp⟩ := a.retract
  obtain ⟨e, he⟩ := a.split
  exact ⟨p, hp, e, he⟩

/-- The ambient moving wires, then the literal duplicate coefficients.
The other three column types are fixed by the jet data. -/
abbrev systems (W : FI) (h d R : ℕ) (I X O : FI) : Systems :=
  ⟨W, FI.of (Coeff h d R), I, X, O⟩

namespace Basis

variable {a} (b : a.Basis) (I X O : FI)

/-- Write a lattice element in the ambient wires and copy its
coefficient coordinates. -/
def graph : (Source a.forgotten h d R → ℤ) →ₗ[ℤ] (W.α ⊕ Coeff h d R → ℤ) where
  toFun y := Sum.elim (b.lift y).val (fun z => y (.inr (.inr z)))
  map_add' x y := by ext (j | j) <;> simp
  map_smul' r x := by
    ext (j | j)
    · change (b.lift (r • x)).val j = r • (b.lift x).val j
      rw [map_smul]
      rfl
    · rfl

/-- Project away the scalar copy and retract the moving restriction. -/
def back : (W.α ⊕ Coeff h d R → ℤ) →ₗ[ℤ] (Source a.forgotten h d R → ℤ) :=
  b.lift.symm.toLinearMap.comp (b.retraction.comp (LinearMap.funLeft ℤ ℤ Sum.inl))

theorem back_graph : b.back.comp b.graph = LinearMap.id := by
  apply LinearMap.ext
  intro y
  change b.lift.symm (b.retraction (b.lift y).val) = y
  rw [b.left, LinearEquiv.symm_apply_apply]

/-- The graph is already split integrally. Its scale in the
odd-left-inverse formulation is one. -/
def diagram : IntegralDiagram (systems W h d R I X O).shape a.forgotten h d R where
  matrix := toMatrix' b.graph
  inverse := toMatrix' b.back
  scale := 1
  odd := odd_one
  inverse_mul := by rw [← toMatrix'_comp, b.back_graph, toMatrix'_id, one_smul]
  duplicate := ⟨Sum.inr, Sum.inr_injective⟩
  diagonal z j := by
    rw [toMatrix'_apply]
    change (Pi.single j 1 : Source a.forgotten h d R → ℤ) (Sum.inr (Sum.inr z)) = _
    simp only [Pi.single_apply, eq_comm]

/-- Evaluation on an integral column recovers the actual moving vector
and its actual coefficient list, independently of how it was lifted. -/
theorem diagram_lift (x : a.U) :
    mv (b.diagram I X O).matrix (b.lift.symm x) =
      Sum.elim x.val (fun z => a.read x (.inr z)) := by
  change mv (toMatrix' b.graph) _ = _
  rw [mv_eq_mulVec, toMatrix'_mulVec]
  funext j
  cases j with
  | inl i =>
    change (b.lift (b.lift.symm x)).val i = x.val i
    rw [LinearEquiv.apply_symm_apply]
  | inr z =>
    change b.lift.symm x (.inr (.inr z)) = a.read x (.inr z)
    rw [← b.read (b.lift.symm x) (.inr z), LinearEquiv.apply_symm_apply]

end Basis
end Restriction

end
end SectionConjecture.LogBound.JointPlan.Centres
