import SectionConjecture.LogBound.FlagChanges.Common
import SectionConjecture.LogBound.JointPlan.Centres.MarkedReadGraph
import SectionConjecture.LogBound.JointPlan.Centres.ReducedGraph
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Arithmetic transport of the two readings on a digit band

For #2720 and trmark 7–31. An element of the tensor graph modulo a digit
power is represented by one integral vector in the restriction. Use this
to compare the simultaneous polynomial and coefficient readings before
adjoining the literal duplicate or changing polynomial frames.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires
open TensorProduct ClearedLattice

variable (K : Region) {L J : Type} [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]

/-- Read a tensor in the actual wire coordinates of the digit band. -/
abbrev wordCoordinates (L : Type) [Fintype L] [DecidableEq L] :=
  piScalarRight ℤ (Word K) (Word K) L

private theorem coordinates_one (x : L → ℤ) :
    wordCoordinates K L (1 ⊗ₜ[ℤ] x) = reduce K x := by
  simp [wordCoordinates, piScalarRight_apply, zsmul_eq_mul]
  rfl

/-- Both finite outputs come from *one* integral lift of the moving input. -/
theorem readGraph_words {U : Submodule ℤ (L → ℤ)} (f : U →ₗ[ℤ] (J → ℤ))
    (x : Word K ⊗[ℤ] (L → ℤ)) (y : Word K ⊗[ℤ] (J → ℤ)) :
    readGraph (Word K) f x y ↔
      ∃ u : U, reduce K u.val = wordCoordinates K L x ∧
        reduce K (f u) = wordCoordinates K J y := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    obtain ⟨u, rfl⟩ := TensorProduct.mk_surjective (R := ℤ) (S := Word K) (M := U)
      (fun v => ZMod.intCast_surjective v) z
    refine ⟨u, ?_, ?_⟩ <;> rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul,
      coordinates_one]
    rfl
  · rintro ⟨u, h, h'⟩
    refine ⟨1 ⊗ₜ[ℤ] u, (wordCoordinates K L).injective ?_, (wordCoordinates K J).injective ?_⟩
    · rw [LinearMap.baseChange_tmul, coordinates_one]
      exact h
    · rw [LinearMap.baseChange_tmul, coordinates_one]
      exact h'

/-- Conjugate an action on the tensor product into band coordinates. -/
def wordAction (e : (Word K ⊗[ℤ] (L → ℤ)) ≃ₗ[Word K] (Word K ⊗[ℤ] (L → ℤ))) :
    AddAut (Columns L K) :=
  (((wordCoordinates K L).symm.trans e).trans (wordCoordinates K L)).toAddEquiv

/-- In coordinates the induced change is conjugation by the tensor equivalence. -/
theorem wordAction_apply
    (e : (Word K ⊗[ℤ] (L → ℤ)) ≃ₗ[Word K] (Word K ⊗[ℤ] (L → ℤ))) (x : Columns L K) :
    wordAction K e x = wordCoordinates K L (e ((wordCoordinates K L).symm x)) := rfl

namespace Basis

open FlagChanges

variable {W : FI} {h d R : ℕ} {a : Restriction W h d R} (b b' : a.Basis)


/-- Joint reading in the prescribed monomial coordinates, before applying
the short polynomial frame or copying the coefficient block. -/
def jointRead (x : b.allowed K) : Columns (Request h d ⊕ Coeff h d R) K :=
  fun j => (b.coords K).symm x (.inr j)

/-- Reduction on a restricted vector reads the prescribed integral outputs. -/
theorem jointRead_reduce (u : a.U) (hu : reduce K u.val ∈ b.allowed K) :
    b.jointRead K ⟨_, hu⟩ = reduce K (a.read u) := by
  have he : (b.coords K).symm ⟨_, hu⟩ = reduce K (b.lift.symm u) := by
    apply (b.coords K).symm_apply_eq.mpr
    exact Subtype.ext (b.coords_reduce K u).symm
  funext j
  change (b.coords K).symm ⟨_, hu⟩ (.inr j) = _
  rw [he]
  have hr : b.lift.symm u (.inr j) = a.read u j := by
    rw [← b.read (b.lift.symm u) j, LinearEquiv.apply_symm_apply]
  exact congrArg (Int.cast : ℤ → Word K) hr

/-- The tensor graph at the band is exactly the graph of the joint
reading on the allowed subgroup, in any integral splitting. -/
theorem readGraph_iff_jointRead (x : Columns W.α K) (y : Columns (Request h d ⊕ Coeff h d R) K) :
    readGraph (Word K) a.read ((wordCoordinates K W.α).symm x)
        ((wordCoordinates K (Request h d ⊕ Coeff h d R)).symm y) ↔
      ∃ hx : x ∈ b.allowed K, b.jointRead K ⟨x, hx⟩ = y := by
  rw [readGraph_words, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨(b.mem_allowed K _).mpr ⟨u, rfl⟩, b.jointRead_reduce K u _⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨u, rfl⟩ := (b.mem_allowed K _).mp hx
    exact ⟨u, rfl, (b.jointRead_reduce K u hx).symm⟩

variable (e : (Word K ⊗[ℤ] (W.α → ℤ)) ≃ₗ[Word K] (Word K ⊗[ℤ] (W.α → ℤ)))
  (g : (Word K ⊗[ℤ] (Request h d ⊕ Coeff h d R → ℤ)) ≃ₗ[Word K]
    (Word K ⊗[ℤ] (Request h d ⊕ Coeff h d R → ℤ)))
  (graph : ∀ x y, readGraph (Word K) a.read (e x) (g y) ↔ readGraph (Word K) a.read x y)

include graph in
/-- Graph comparison in wire coordinates at the two ends of a route. -/
theorem jointRead_change (x : Columns W.α K) (y : Columns (Request h d ⊕ Coeff h d R) K) :
    (∃ hx : wordAction K e x ∈ b'.allowed K,
      b'.jointRead K ⟨_, hx⟩ = wordAction K g y) ↔
    ∃ hx : x ∈ b.allowed K, b.jointRead K ⟨_, hx⟩ = y := by
  rw [← b'.readGraph_iff_jointRead, ← b.readGraph_iff_jointRead]
  rw [wordAction_apply, wordAction_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, graph]

include graph in
/-- Transport of the allowed subgroup does not require equivariance
of either of the two chosen splittings. -/
theorem carries_of_graph : Carries (wordAction K e) (b.allowed K) (b'.allowed K) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (wordAction K g).surjective (b'.jointRead K ⟨_, hx⟩)
    exact ((b.jointRead_change K b' e g graph x y).mp ⟨hx, hy.symm⟩).choose
  · intro hx
    exact ((b.jointRead_change K b' e g graph x _).mpr ⟨hx, rfl⟩).choose

/-- The same restricted input change transports both readings. -/
theorem jointRead_restrict (x : b.allowed K) :
    b'.jointRead K ((b.carries_of_graph K b' e g graph).restrict x) =
      wordAction K g (b.jointRead K x) := by
  obtain ⟨_, h⟩ := (b.jointRead_change K b' e g graph x.val _).mpr ⟨x.property, rfl⟩
  exact h

/-- A marking transition from the arithmetic graph. Only the two actions
on the prescribed output blocks have to be identified. The moving input
and both restrictions are forced by the graph. -/
def transitionOfGraph (I X O : FI) (F F' T : ShortTranslations.Frame h K.len)
    (u : AddAut (Columns (Coeff h d R) K)) (v : Others (systems W h d R I X O).shape K)
    (coeff : ∀ y : Columns (Request h d ⊕ Coeff h d R) K,
      u (fun j => y (.inr j)) = fun j => wordAction K g y (.inr j))
    (poly : ∀ y : Columns (Request h d ⊕ Coeff h d R) K,
      polynomial K F' d (fun j => wordAction K g y (.inl j)) =
        T.act d (polynomial K F d (fun j => y (.inl j)))) :
    Transition (b.ingress K I X O F) (b'.ingress K I X O F') where
  moving := wordAction K e
  torus := u
  others := v
  frame := T
  carries := b.carries_of_graph K b' e g graph
  coeff := by
    intro x
    change ↥(b.allowed K) at x
    change u (fun j => b.jointRead K x (.inr j)) =
      fun j => b'.jointRead K ((b.carries_of_graph K b' e g graph).restrict x) (.inr j)
    exact (coeff _).trans (congrArg (fun y : Columns (Request h d ⊕ Coeff h d R) K =>
      fun j => y (.inr j)) (b.jointRead_restrict K b' e g graph x).symm)
  poly := by
    intro x
    change ↥(b.allowed K) at x
    change polynomial K F' d (fun j =>
      b'.jointRead K ((b.carries_of_graph K b' e g graph).restrict x) (.inl j)) =
        T.act d (polynomial K F d (fun j => b.jointRead K x (.inl j)))
    exact (congrArg (fun y : Columns (Request h d ⊕ Coeff h d R) K =>
      polynomial K F' d (fun j => y (.inl j))) (b.jointRead_restrict K b' e g graph x)).trans
        (poly _)

end Basis
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
