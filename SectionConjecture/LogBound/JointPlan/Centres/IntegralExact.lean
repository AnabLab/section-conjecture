import Mathlib.RingTheory.Localization.Rat
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Integral kernel tests over characteristic-zero fields

Clear denominators on the middle vector to obtain rational preimages,
and on the input vector to verify the vanishing of the composite.
The resulting exact sequence of rational vector spaces extends to L.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Matrix OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

private theorem clear_vector {ι : Type} [Finite ι] (x : ι → ℚ) :
    ∃ d : ℚ, d ≠ 0 ∧ ∃ z : ι → ℤ, (fun i => (z i : ℚ)) = d • x := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose z hz using hd
  refine ⟨d.val, ?_, z, ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero d.property
  · funext i
    exact (hz i).trans (Algebra.smul_def _ _)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- An integral kernel-image test gives exactness after any extension of ℚ. -/
theorem integral_exact (A : Matrix I J ℚ) (B : Matrix J K ℤ)
    (h : ∀ x : J → ℤ, A *ᵥ (fun j => (x j : ℚ)) = 0 ↔ ∃ y : K → ℤ, B *ᵥ y = x)
    (L : Type) [Field L] [CharZero L] (x : J → L) :
    A.map (algebraMap ℚ L) *ᵥ x = 0 ↔
      ∃ y : K → L, B.map (Int.cast : ℤ → L) *ᵥ y = x := by
  have castB (w : K → ℤ) :
      (fun j => ((B *ᵥ w) j : ℚ)) =
        B.map (Int.castRingHom ℚ) *ᵥ (fun k => (w k : ℚ)) :=
    funext ((Int.castRingHom ℚ).map_mulVec B w)
  have hQ : Function.Exact (B.map (Int.castRingHom ℚ)).mulVec A.mulVec := by
    intro v
    constructor
    · intro hv
      obtain ⟨d, hd, z, hz⟩ := clear_vector v
      have hk : A *ᵥ (fun j => (z j : ℚ)) = 0 := by
        rw [hz, Matrix.mulVec_smul, hv, smul_zero]
      obtain ⟨w, hw⟩ := (h z).mp hk
      refine ⟨d⁻¹ • (fun k => (w k : ℚ)), ?_⟩
      rw [Matrix.mulVec_smul, ← castB w, hw, hz, inv_smul_smul₀ hd]
    · rintro ⟨y, rfl⟩
      obtain ⟨d, hd, w, hw⟩ := clear_vector y
      have he := (h (B *ᵥ w)).mpr ⟨w, rfl⟩
      rw [castB w, hw, Matrix.mulVec_smul, Matrix.mulVec_smul] at he
      exact (smul_eq_zero_iff_right hd).mp he
  have hL := (mat_exact_scalar (algebraMap ℚ L) (B.map (Int.castRingHom ℚ)) A).mpr hQ
  have hc : (B.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) = B.map (Int.cast : ℤ → L) := by
    ext i j
    simp [Matrix.map_apply]
  rw [hc] at hL
  exact hL x

end SectionConjecture.LogBound.JointPlan.Centres
