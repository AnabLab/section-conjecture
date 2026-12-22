import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Trace

/-!
# An integral rank-one operator from a missing translation, §11

With W the preimage of the translation group at level n+1, a missing
element of order two gives a vector x with 2ⁿx outside W. A coordinate
of a Smith basis then gives a primitive row that annihilates W modulo
2^(n+1). The corresponding rank-one operator has trace exactly one.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

lemma dyadic_dvd_of_not_dvd {a : ℤ_[2]} {n : ℕ}
    (h : ¬ a ∣ (2 : ℤ_[2]) ^ n) : (2 : ℤ_[2]) ^ (n + 1) ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  have hn : n < a.valuation := by
    by_contra! he
    apply h
    nth_rw 1 [PadicInt.unitCoeff_spec ha]
    simpa using mul_dvd_mul (isUnit_iff_dvd_one.mp (PadicInt.unitCoeff ha).isUnit)
      (pow_dvd_pow (2 : ℤ_[2]) he)
  simpa [Ideal.mem_span_singleton] using (PadicInt.mem_span_pow_iff_le_valuation a ha (n + 1)).mpr hn

variable {T : Type} [AddCommGroup T] [Module ℤ_[2] T]
  [Module.Free ℤ_[2] T] [Module.Finite ℤ_[2] T]

theorem primitive_row (W : Submodule ℤ_[2] T) {n : ℕ} {x : T}
    (hx : (2 ^ n : ℕ) • x ∉ W) :
    ∃ X : Module.End ℤ_[2] T, LinearMap.trace ℤ_[2] T X = 1 ∧
      ∀ w ∈ W, ∃ y : T, X w = (2 ^ (n + 1) : ℕ) • y := by
  classical
  obtain ⟨k, D⟩ := W.smithNormalForm (Module.finBasis ℤ_[2] T)
  obtain ⟨i, hi⟩ : ∃ i, (2 ^ n : ℕ) • D.bM i ∉ W := by
    by_contra! h
    apply hx
    rw [← D.bM.sum_repr x, Finset.smul_sum]
    exact W.sum_mem fun i _ => by rw [smul_comm]; exact W.smul_mem _ (h i)
  refine ⟨(D.bM.coord i).smulRight (D.bM i), ?_, fun w hw => ?_⟩
  · rw [LinearMap.trace_smulRight]
    simp
  have hd : (2 : ℤ_[2]) ^ (n + 1) ∣ D.bM.coord i w := by
    by_cases h : i ∈ Set.range D.f
    · obtain ⟨j, rfl⟩ := h
      have ha : ¬ D.a j ∣ (2 : ℤ_[2]) ^ n := by
        rintro ⟨c, hc⟩
        apply hi
        rw [← Nat.cast_smul_eq_nsmul ℤ_[2], Nat.cast_pow, Nat.cast_ofNat,
          hc, mul_comm, mul_smul, ← D.snf]
        exact W.smul_mem c (D.bN j).property
      have hd := dyadic_dvd_of_not_dvd ha
      refine hd.trans ?_
      have he := LinearMap.congr_fun (D.coord_apply_embedding_eq_smul_coord (i := j)) ⟨w, hw⟩
      exact ⟨D.bN.coord j ⟨w, hw⟩, he⟩
    · rw [show D.bM.coord i w = 0 from D.le_ker_coord_of_notMem_range h hw]
      exact dvd_zero _
  obtain ⟨c, hc⟩ := hd
  refine ⟨c • D.bM i, ?_⟩
  rw [LinearMap.smulRight_apply, hc, mul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[2],
    Nat.cast_pow, Nat.cast_ofNat]

end SectionConjecture.LogBound.Kummer
