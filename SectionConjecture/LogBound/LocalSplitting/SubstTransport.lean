import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# Change of coefficient field in a substitution

Proof-InternalSpecialization §1. Transport the coefficients of the
arguments and the marked series to the packet embedding. The retained
axes and the exponents stay fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux MovingGates Specialize

variable {J I K L : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
  [Field K] [Field L] (g : K →+* L) {s : Subst J I K} {t : Subst J I L}
  (hm : t.moved = s.moved) (hi : t.ι = s.ι)
  (hu : ∀ j ∈ s.moved, t.U j = up g (s.U j))

include hm hi hu in
/-- Changing the coefficients commutes with the formal substitution. -/
theorem MovingGates.Subst.run_up (f : Puiseux J K) :
    t.run (up g f) = up g (s.run f) := by
  have hr (i : J → ℤ) : t.rename i = s.rename i :=
    funext fun x => by rw [Subst.rename_apply, Subst.rename_apply, hm, hi]
  have hp (i : J → ℤ) : t.prodU i = up g (s.prodU i) := by
    rw [Subst.prodU, Subst.prodU, hm, map_prod]
    exact Finset.prod_congr rfl fun j hj => by rw [hu j hj, map_pow]
  -- The single terms agree.
  have ht (i : J → ℤ) : t.term (up g f) i = up g (s.term f i) := by
    simp only [Subst.term, hm]
    split_ifs
    · rw [map_mul, up_single, coeff_up, hr, hp]
    · rw [map_zero]
  -- Compare a coefficient on one partial sum that is large enough for both sides.
  ext a
  obtain ⟨u, h1, h2⟩ := ((t.soon (up g f) a).and (s.soon f a)).exists
  rw [coeff_up, ← h1, ← h2, Finset.sum_congr rfl fun i _ => ht i, ← map_sum (up g), coeff_up]

set_option linter.unusedSectionVars false in
include hm hi hu in
/-- The absolute convergence and majorant hypotheses pass to the same
tuple at the corresponding embedding of the new coefficients. -/
theorem LocalSplitting.RunConv.up_coeff {W : Type*} [NormedField W] {σ : L →+* W}
    {z : I → W} {f : Puiseux J K} (hf : LocalSplitting.RunConv s (σ.comp g) z f) :
    LocalSplitting.RunConv t σ z (up g f) := by
  have hterm (x : Puiseux I K) (a : I → ℤ) :
      Puiseux.term σ z (up g x) a = Puiseux.term (σ.comp g) z x a := rfl
  have hpt : majPt t σ z = majPt s (σ.comp g) z := by
    funext j
    by_cases hj : j ∈ s.moved
    · simp only [majPt, hm, hj, ↓reduceIte, hu j hj, hterm]
    · simp only [majPt, hm, hj, ↓reduceIte, hi]
  refine ⟨fun j hj => ?_, fun i hs j hj h0 => ?_, ?_⟩
  · rw [hm] at hj
    rw [hu j hj, absolute_up]
    exact hf.U j hj
  · rw [support_up] at hs
    rw [hm] at hj
    rw [hi] at h0
    exact hf.reg i hs j hj h0
  · rw [hpt]
    exact hf.maj

end SectionConjecture.LogBound
