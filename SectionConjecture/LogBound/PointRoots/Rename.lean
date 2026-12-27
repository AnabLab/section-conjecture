import SectionConjecture.LogBound.ScalarGates.MixedRoots
import SectionConjecture.LogBound.ArcGates.Centre

/-!
# Inserting the displacements into the full slot set

Proof-OrdinaryRun §9.1. The point series are built before the
two ramp axes are added. Extending by zero costs no slope.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PointRoots

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open ScalarGates
open scoped Classical

variable {I L K : Type} [Field K] (ι : I ↪ L) {f : Puiseux I K}

theorem free_rename {a : L} (ha : a ∉ Set.range ι) :
    rename ι f ∈ freeOf a := by
  intro i hi
  rw [support_rename] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact pad_off ι j ha

theorem based_rename (hf : Based f) : Based (rename ι f) := by
  intro i hi
  rw [support_rename] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  have h := hf j hj
  exact lt_of_le_of_ne ((pad_nonneg ι j).mpr h.le)
    (fun hz => h.ne ((pad_injective ι) (hz.symm.trans (map_zero _).symm)).symm)

variable [Fintype I] [Fintype L] {e : L → ℕ+} {g : L → ℝ} {v : Option Nat.Primes}
  {σ : K →+* completedAt v}

/-- Keep the same offset including the wild loss on the original axes. -/
theorem bill_rename {b : ℝ} (H : Bill (e ∘ ι) v σ (g ∘ ι) 0 b f) :
    Bill e v σ g 0 b (rename ι f) := by
  have hp := H.pole.rename ι
  have hb := H.bulk.rename ι
  rw [map_zero] at hp hb
  exact ⟨hp, hb⟩

variable [CharZero K]

/-- The marked radical is unchanged as a formal series when the two
extra axes are inserted. -/
theorem radical_rename (hf : Based f) (N : ℕ) :
    (radical N (rename ι f) : Puiseux L K) =
      rename ι (radical N f : Puiseux I K) := by
  have hf' := based_rename ι hf
  rw [radical_eq hf', radical_eq hf]
  let a := PowerSeries.binomialSeries K (1 / (N : ℚ))
  have eq (n : ℕ) :
      (∑ k ∈ Finset.range n, HahnSeries.C (PowerSeries.coeff k a) * (rename ι f) ^ k) =
      rename ι (∑ k ∈ Finset.range n, HahnSeries.C (PowerSeries.coeff k a) * f ^ k) := by
    simp only [map_sum, map_mul, map_pow, rename_C]
  ext i
  by_cases hi : i ∈ Set.range (pad ι)
  · obtain ⟨j, rfl⟩ := hi
    obtain ⟨n, hn, hm⟩ :=
      ((plunge_soon hf' a (pad ι j)).and (plunge_soon hf a j)).exists
    rw [coeff_rename, ← hn, ← hm, eq, coeff_rename]
  · obtain ⟨n, hn⟩ := (plunge_soon hf' a i).exists
    rw [← hn, eq, coeff_rename_off _ _ hi, coeff_rename_off _ _ hi]

theorem eval_radical_rename (z : L → completedAt v) (hf : Based f) (N : ℕ) :
    eval σ z (radical N (rename ι f) : Puiseux L K) =
      eval σ (z ∘ ι) (radical N f : Puiseux I K) := by
  rw [radical_rename ι hf, eval_rename]

end
end SectionConjecture.LogBound.PointRoots
