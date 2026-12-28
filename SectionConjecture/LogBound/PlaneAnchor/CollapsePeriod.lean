import SectionConjecture.LogBound.PlaneAnchor.ContinuedFrame
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Read the continued period matrix before assuming it is a unit

The rows retain the adapted order waist, component, graph. All columns
retain the measured order. A vector in the kernel has zero waist
readings, hence arises from the de Rham map on the incidence cone.
Its remaining readings detect the same class by the period comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

local notation "φ" => algebraMap ℚ ℂ

variable {G I n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- Test the waist rows on arbitrary linear combinations, but read
component and graph integrals only on the lifted central basis. -/
theorem period_from_rows (e : n ≃ G ⊕ I ⊕ G)
    (U : Matrix n n ℂ) (A : Matrix n c ℚ) (K : Matrix n c ℂ) (P : GL c ℂ)
    (R : G → (n → ℂ) → ℂ)
    (inj : Function.Injective A.mulVec)
    (zero : ∀ i k, A (e.symm (.inl i)) k = 0)
    (residue : ∀ i, ∃ a : ℂ, a ≠ 0 ∧ ∀ v, (U *ᵥ v) (e.symm (.inl i)) = a * R i v)
    (vanish : ∀ i k, R i (K.col k) = 0)
    (lift : ∀ v, (∀ i, R i v = 0) → ∃ y, K *ᵥ y = v)
    (read : ∀ t k, (U *ᵥ K.col k) (e.symm (.inr t)) =
      (A.map φ *ᵥ P.val.col k) (e.symm (.inr t))) :
    U * K = A.map φ * P.val ∧ IsUnit U := by
  have period : U * K = A.map φ * P.val := by
    ext l k
    obtain ⟨i | t, rfl⟩ := e.symm.surjective l
    · obtain ⟨a, _, ha⟩ := residue i
      change (U *ᵥ K.col k) _ = _
      rw [ha, vanish, mul_zero]
      simp [Matrix.mul_apply, zero]
    · exact read t k
  refine ⟨period, Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  change Function.Injective U.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  change U *ᵥ v = 0 at hv
  obtain ⟨y, rfl⟩ := lift v fun i => by
    obtain ⟨a, ha, eq⟩ := residue i
    apply (mul_eq_zero.mp _).resolve_left ha
    rw [← eq, hv]
    rfl
  rw [Matrix.mulVec_mulVec, period, ← Matrix.mulVec_mulVec] at hv
  have hy : P.val *ᵥ y = 0 :=
    (A.injective_mulVec_map_iff φ).mpr inj (hv.trans (Matrix.mulVec_zero _).symm)
  have h : y = 0 := Matrix.mulVec_injective_iff_isUnit.mpr P.isUnit
    (hy.trans (Matrix.mulVec_zero _).symm)
  rw [h, Matrix.mulVec_zero]

/-- The change to the continued marking acts on both sides of the
comparison. Its de Rham columns do not change. -/
theorem period_in_marking (F : LinkFrame n) (A B : Matrix n c ℚ) (K : Matrix n c ℂ)
    (P : GL c ℂ) (period : F.U.val * K = A.map φ * P.val)
    (hb : F.g.val * A = B) :
    F.continued * K = B.map φ * P.val := by
  rw [continued, Matrix.mul_assoc, period, ← Matrix.mul_assoc, ← Matrix.map_mul, hb]

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
