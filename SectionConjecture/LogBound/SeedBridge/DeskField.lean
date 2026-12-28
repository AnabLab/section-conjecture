import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The marked generic point in a finite extension
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

/-- The entire evaluation on a refined desk is defined over one finite
extension of the chosen field of functions. -/
theorem finite_desk_evaluation {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {M : IntermediateField ℚ ℂ} (D : Desk M) (alg : ∀ w : M, IsAlgebraic K w.val) :
    ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      ∃ δ : D.A →+* L, (algebraMap L ℂ).comp δ = D.a.toRingHom ∧ Function.Injective δ := by
  have ht : Algebra.FiniteType ℚ D.A :=
    Algebra.FiniteType.trans (S := D.E) inferInstance inferInstance
  obtain ⟨s, hs⟩ := ht.out
  let φ := D.a.toRingHom
  let S := φ '' (s : Set D.A)
  let L := IntermediateField.adjoin K S
  have fin : Finite S := (s.finite_toSet.image φ).to_subtype
  have fd : FiniteDimensional K L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨x, _, rfl⟩
    change IsIntegral K (D.a x)
    rw [← D.eq x]
    exact (alg (D.val x)).isIntegral
  have mem (x : D.A) : φ x ∈ L := by
    have hx : x ∈ Algebra.adjoin ℚ (s : Set D.A) := by simp [hs]
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K S ⟨x, hx, rfl⟩
    | algebraMap q =>
      rw [RingHom.map_rat_algebraMap]
      exact SubfieldClass.ratCast_mem L q
    | add x y _ _ hx hy =>
      rw [map_add]
      exact L.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact L.mul_mem hx hy
  exact ⟨L, fd, φ.codRestrict L mem, RingHom.ext fun _ => rfl,
    RingHom.injective_codRestrict.mpr D.generic⟩

end SectionConjecture.LogBound.SeedBridge
