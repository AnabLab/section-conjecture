import SectionConjecture.LogBound.MarkedCharts.Sew

/-!
# Setting the right variables to zero

The range of sew consists of the series supported on nonnegative
exponents. On this subring setting a block of variables to zero
preserves multiplication.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence.VolumeComparison MarkedCharts

open scoped Classical

variable {A B K : Type} [Fintype A] [Fintype B] [Field K]

/-- Restrict regular series to the face on which all right variables vanish. -/
def dropRight : (sew (A ⊕ B) K).range →+* Puiseux (A ⊕ B) K :=
  let e := RingEquiv.ofBijective (sew (A ⊕ B) K).rangeRestrict
    ⟨fun _x _y h => sew_injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let d : A ⊕ B → K := Sum.elim (fun _ => 1) (fun _ => 0)
  (sew (A ⊕ B) K).comp ((MvPowerSeries.rescale d).comp e.symm.toRingHom)

/-- The retained coefficients are precisely those of right exponent zero. -/
theorem coeff_dropRight (f : (sew (A ⊕ B) K).range) (i : A ⊕ B → ℤ) :
    (dropRight f).coeff i =
      if (∀ j : B, i (.inr j) = 0) then f.val.coeff i else 0 := by
  let e := RingEquiv.ofBijective (sew (A ⊕ B) K).rangeRestrict
    ⟨fun _x _y h => sew_injective (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let d : A ⊕ B → K := Sum.elim (fun _ => 1) (fun _ => 0)
  let g := e.symm f
  have hg : sew (A ⊕ B) K g = f.val := congrArg Subtype.val (e.apply_symm_apply f)
  change (sew (A ⊕ B) K (MvPowerSeries.rescale d g)).coeff i = _
  rw [← hg]
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := (Sew.mem_range_extend i).mpr hi
    rw [coeff_sew, coeff_sew, MvPowerSeries.coeff_rescale, Finsupp.prod]
    have test : (∀ j : B, Sew.extend (A ⊕ B) n (.inr j) = 0) ↔
        ∀ j : B, n (.inr j) = 0 := by simp [Sew.extend]
    by_cases hn : ∀ j : B, n (.inr j) = 0
    · rw [if_pos (test.mpr hn), Finset.prod_eq_one, one_mul]
      rintro (j | j) hj
      · exact one_pow _
      · exact (Finsupp.mem_support_iff.mp hj (hn j)).elim
    rw [if_neg (mt test.mp hn)]
    obtain ⟨j, hj⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj), zero_mul]
    exact zero_pow hj
  simp [coeff_sew_of_not_nonneg _ hi]

end SectionConjecture.LogBound.TraceCharts
