import SectionConjecture.LogBound.SeedEstimates.NodeFrame

/-!
# Fixed coordinate vectors for the projected frame

Addendum, Proposition "The moving system" (M3). At each step of a quotient
flag, use the ranks of the limiting projections to choose coordinate vectors
whose projections form a basis. The choice can be made over the generic
field before taking any complex evaluations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open Submodule

variable {K : Type} [Field K] {n : ℕ}

/-- The projection defined by row-replacement ratios has a full-rank
submatrix on the selected rows. This applies in particular when `D` is
one coefficient of the corresponding row minor. -/
theorem rank_ratio_projection {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (D : (J → I) → K) (ρ : J → I)
    (hne : D ρ ≠ 0) (hzero : ∀ τ, ¬ Function.Injective τ → D τ = 0) :
    Fintype.card J ≤ (Matrix.of (fun i j => D (Function.update ρ j i) / D ρ) *
      Matrix.of (fun j i => if ρ j = i then (1 : K) else 0)).rank := by
  let U := Matrix.of fun i j => D (Function.update ρ j i) / D ρ
  let V := Matrix.of fun j i => if ρ j = i then (1 : K) else 0
  have hρ : Function.Injective ρ := Classical.byContradiction fun h => hne (hzero ρ h)
  have sub : (U * V).submatrix ρ ρ = 1 := by
    ext j k
    simp [Matrix.mul_apply, V, hρ.eq_iff, Matrix.one_apply]
    by_cases h : j = k
    · subst k
      simp [U, hne]
    · have hz : D (Function.update ρ k (ρ j)) = 0 := by
        apply hzero
        intro inj
        exact h (inj (by simp [h]))
      simp [U, h, hz]
  simpa only [sub, Matrix.rank_one] using (U * V).rank_submatrix_le ρ ρ

/-- Choose one column at each required degree, giving an invertible matrix.
Adding the least degree last leaves strictly fewer columns already chosen
than the rank at that degree. Equal degrees and zero dimension are allowed. -/
theorem exists_projected_columns (e : Fin n → ℤ) (P : ℤ → Matrix (Fin n) (Fin n) K)
    (h : ∀ p, Fintype.card (StepIx e p) ≤ (P p).rank) :
    ∃ v : Fin n → Fin n, (Matrix.of fun i j => P (e j) i (v j)).det ≠ 0 := by
  classical
  let c (v : Fin n → Fin n) (j : Fin n) := (P (e j)).col (v j)
  have choose (s : Finset (Fin n)) : ∃ v, LinearIndepOn K (c v) (s : Set (Fin n)) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨id, by simp only [Finset.coe_empty, linearIndepOn_empty]⟩
      obtain ⟨j, hj, least⟩ := s.exists_min_image e hs
      let t := s.erase j
      have ht : t ⊂ s := Finset.erase_ssubset hj
      obtain ⟨v, hv⟩ := ih t ht
      have hr : t.card < (P (e j)).rank := by
        refine (Finset.card_lt_card ht).trans_le (le_trans ?_ (h (e j)))
        rw [← Fintype.card_coe s]
        exact Fintype.card_le_of_injective
          (fun i : s => (⟨i.val, least _ i.property⟩ : StepIx e (e j)))
          fun _ _ he => Subtype.ext (congrArg (fun q : StepIx e (e j) => q.val) he)
      have out : ∃ k, (P (e j)).col k ∉ span K (c v '' (t : Set (Fin n))) := by
        by_contra! hin
        have hle : span K (Set.range (P (e j)).col) ≤ span K (c v '' (t : Set (Fin n))) := by
          apply span_le.mpr
          rintro _ ⟨k, rfl⟩
          exact hin k
        apply hr.not_ge
        rw [Matrix.rank_eq_finrank_span_cols]
        refine (Submodule.finrank_mono hle).trans ?_
        rw [← Set.range_domRestrict]
        exact (finrank_span_eq_card hv).le.trans (Fintype.card_coe t).le
      obtain ⟨k, hk⟩ := out
      let w := Function.update v j k
      have heq : Set.EqOn (c v) (c w) (t : Set (Fin n)) := by
        intro i hi
        have hij := (Finset.mem_erase.mp hi).1
        simp [c, w, hij]
      have hw : c w j ∉ span K (c w '' (t : Set (Fin n))) := by
        rw [← Set.image_congr heq]
        simpa only [c, w, Function.update_self] using hk
      have hl := (hv.congr heq).insert hw
      exact ⟨w, by simpa only [t, ← Finset.coe_insert, Finset.insert_erase hj] using hl⟩
  obtain ⟨v, hv⟩ := choose Finset.univ
  rw [Finset.coe_univ, linearIndepOn_univ_iff] at hv
  refine ⟨v, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    Matrix.mulVec_injective_iff]
  exact hv

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
