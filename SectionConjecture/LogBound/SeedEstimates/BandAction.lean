import SectionConjecture.LogBound.JointPlan.Centres.DigitIngress
import SectionConjecture.LogBound.SeedEstimates.ArithmeticMarking

/-!
# Arithmetic matrices on the marked digit graph

For #2720, trmark 7–31 and 340–346. At the finite level the actions on
the joint readings are reductions of the two integral matrices. Identify
them after cancelling the intermediate scalar extension. The required
input precision is measured in the original stable frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Matrix TensorProduct Transport JointPlan.Centres JointPlan.Centres.Restriction

namespace RationalRead

open Module JointPlan.Centres.ClearedLattice TensorProduct.AlgebraTensorModule

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem cancel_coordinates {A : Type} [CommRing A] [Algebra ℤ_[2] A]
    (x : ℤ_[2] ⊗[ℤ] (I → ℤ)) :
    piScalarRight ℤ A A I (cancelBaseChange ℤ ℤ_[2] A A (I → ℤ) (1 ⊗ₜ[ℤ_[2]] x)) =
      (algebraMap ℤ_[2] A) ∘ piScalarRight ℤ ℤ_[2] ℤ_[2] I x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [tmul_add, map_add, map_add, hx, hy, map_add]
    ext j
    simp
  | tmul r v =>
    rw [cancelBaseChange_tmul, piScalarRight_apply, piScalarRightHom_tmul,
      piScalarRight_apply, piScalarRightHom_tmul]
    ext j
    simp [Algebra.smul_def]

private theorem frame_coordinates (e : (ℤ_[2] ⊗[ℤ] (I → ℤ)) ≃ₗ[ℤ_[2]] (ℤ_[2] ⊗[ℤ] (I → ℤ)))
    (x : ℤ_[2] ⊗[ℤ] (I → ℤ)) :
    piScalarRight ℤ ℤ_[2] ℤ_[2] I (e x) =
      (frameGL (standardFrame I) (standardFrame I) e).val *ᵥ piScalarRight ℤ ℤ_[2] ℤ_[2] I x := by
  have eq (y) : ⇑((standardFrame I).repr y) = piScalarRight ℤ ℤ_[2] ℤ_[2] I y := by
    ext j
    rw [standardFrame, Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr]
    rfl
  rw [← eq, ← eq]
  exact (LinearMap.toMatrix_mulVec_repr (standardFrame I) (standardFrame I) e.toLinearMap x).symm

/-- The action used on the finite graph is ordinary matrix reduction
in the very same integral coordinates. -/
theorem wordAction_matrix (K : Region)
    (e : (ℤ_[2] ⊗[ℤ] (I → ℤ)) ≃ₗ[ℤ_[2]] (ℤ_[2] ⊗[ℤ] (I → ℤ))) (x : Columns I K) :
    let _ := (PadicInt.toZModPow (p := 2) K.len).toAlgebra
    wordAction K (reduceAction (Word K) e) x =
      opP K (frameGL (standardFrame I) (standardFrame I) e).val x := by
  let _ := (PadicInt.toZModPow (p := 2) K.len).toAlgebra
  let φ := algebraMap ℤ_[2] (Word K)
  obtain ⟨u, hu⟩ := TensorProduct.mk_surjective (R := ℤ) (S := Word K) (M := I → ℤ)
    (fun v => ZMod.intCast_surjective v) ((wordCoordinates K I).symm x)
  rw [TensorProduct.mk_apply] at hu
  have hx : φ ∘ piScalarRight ℤ ℤ_[2] ℤ_[2] I (1 ⊗ₜ[ℤ] u) = x := by
    rw [← cancel_coordinates, cancelBaseChange_tmul, one_smul, hu]
    exact LinearEquiv.apply_symm_apply _ _
  dsimp only
  rw [wordAction_apply, ← hu, opP_eq, op_apply]
  simp only [reduceAction, LinearEquiv.trans_apply, cancelBaseChange_symm_tmul,
    LinearEquiv.baseChange_tmul]
  rw [wordCoordinates, cancel_coordinates, frame_coordinates]
  let g := frameGL (standardFrame I) (standardFrame I) e
  change φ ∘ (g.val *ᵥ _) = g.val.map φ *ᵥ x
  have eq (t : I → ℤ_[2]) : φ ∘ (g.val *ᵥ t) = g.val.map φ *ᵥ (φ ∘ t) :=
    funext fun j => φ.map_mulVec g.val t j
  rw [eq, hx]

/-- Complete an integral basis inside the base change of its ambient submodule. -/
def markedBasis {M : Type} [AddCommGroup M] {N : Submodule ℤ M} (b : Basis I ℤ N) :
    Basis I ℤ_[2] (N.baseChange ℤ_[2]) :=
  (standardFrame I).map ((b.equivFun.symm.baseChange ℤ ℤ_[2] _ _).trans
    (Submodule.toBaseChange.toLinearEquiv ℤ_[2] N))

/-- Computing in the integral marking gives the matrix of the adjusted
route in the corresponding completed basis. -/
theorem frameGL_marked {M Q V : Type} [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V]
    {p : M →ₗ[ℤ] Q} {c : M →ₗ[ℤ] V} {m n : ℕ}
    (r : CompletedRoute ℤ_[2] p c p c)
    (b : Basis I ℤ (JointPlan.Centres.ClearedLattice.model p (c.comp p.ker.subtype) m n)) :
    frameGL (standardFrame I) (standardFrame I) (r.marked b.equivFun.symm) =
      frameGL (markedBasis b) (markedBasis b) (r.adjust m n) := by
  apply Units.ext
  ext i j
  simp only [frameGL, LinearMap.toMatrix_apply, markedBasis, Basis.map_apply,
    Basis.map_repr, LinearEquiv.coe_coe, CompletedRoute.marked, LinearEquiv.trans_apply]
  rfl

end RationalRead

open JointPlan.Centres.ClearedLattice RationalRead

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}

/-- The adjusted lattice for this arithmetic marking. -/
abbrev adjusted (m n : ℕ) :=
  JointPlan.Centres.ClearedLattice.model a.clear.equations.rangeRestrict
    (a.clear.columns.comp a.clear.equations.rangeRestrict.ker.subtype) m n

/-- The adjusted input in the integral marking used by the restriction. -/
def markedMatrix (b : Module.Basis J ℤ (a.adjusted m n))
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) : GL J ℤ_[2] :=
  frameGL (standardFrame J) (standardFrame J) ((a.act v w r).marked b.equivFun.symm)

set_option maxHeartbeats 400000 in
/-- The precision estimate on the completed lattice applies to this
concrete matrix in the basis selected before the levels vary. -/
theorem markedMatrix_level (b : Module.Basis J ℤ (a.adjusted m n)) (hm : 0 < m) (hn : 0 < n)
    (v w : D.1.Mark) (r t : D.1.Route (D.1.loc v) (D.1.loc w)) (l : ℕ)
    (e : GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (a.input v w r) =
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (a.input v w t)) :
    GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b v w r) =
      GeneralLinearGroup.map (PadicInt.toZModPow l) (a.markedMatrix b v w t) := by
  unfold markedMatrix
  rw [frameGL_marked (m := m) (n := n) (a.act v w r) b,
    frameGL_marked (m := m) (n := n) (a.act v w t) b]
  exact a.change_level v w r t hm hn (markedBasis b) l e

end CentralPlan.ArithmeticMarking

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {W : FI} {m n : ℕ}

set_option maxHeartbeats 400000 in
/-- The actual finite matrices act on the joint ingress graph. Any
splittings at the two ends give the same result. The only compatibility
used is that of the integral marking with the cleared equations and read. -/
theorem band_graph (b : Module.Basis W.α ℤ (a.adjusted m n))
    (u : Restriction W h d R) (l t : u.Basis) (hm : 0 < m)
    (hu : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
      ∃ w : u.U, w.val = b.equivFun z.val ∧ (m : ℤ) • u.read w = a.clear.columns z.val.val)
    (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (B : Region) (x : Columns W.α B) (y : Columns (PeriodFlags.Ix h d R) B) :
    (∃ hx : opP B (a.markedMatrix b v w r).val x ∈ t.allowed B,
      t.jointRead B ⟨_, hx⟩ = opP B (a.output.trZ v w r).val y) ↔
    ∃ hx : x ∈ l.allowed B, l.jointRead B ⟨_, hx⟩ = y := by
  let _ := (PadicInt.toZModPow (p := 2) B.len).toAlgebra
  let e := (a.act v w r).marked b.equivFun.symm
  let g := onCompletion (a.output.trZ v w r)
  have graph : ∀ x y,
      readGraph (Word B) u.read (reduceAction (Word B) e x) (reduceAction (Word B) g y) ↔
        readGraph (Word B) u.read x y :=
    (a.act v w r).basis_graph_level b u.read hm hu hc B.len
  have eq := l.jointRead_change B t _ _ graph x y
  have he := wordAction_matrix B e x
  have hg := wordAction_matrix B g y
  dsimp only at he hg
  have hg' : wordAction B (reduceAction (Word B) g) y =
      opP B (a.output.trZ v w r).val y := by
    simpa only [g, frameGL_onCompletion] using hg
  rw [he, hg'] at eq
  exact eq

end CentralPlan.ArithmeticMarking
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
