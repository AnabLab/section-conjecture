import SectionConjecture.LogBound.JointPlan.Centres.GridBounds
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags

/-!
# Standard tapes on a grid

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "How do the bounds pass to the grids?".
At a grid position the chart is the internal matrix of a standard sequence of integral matrices
and the ambient flags are the internal flags of standard sequences. The hypotheses of
`Input.of_tapes` on the pulled back flags and the tape before the jets then come from the same
statements on the standard tapes:

* `complexChart_asMat`, `pull_asFlt`: the complex chart and the pullback commute with the
  transfer;
* `fits_asFlt`, `le_asFlt`, `eq_asFlt`, `finrank_asFlt`, `count_asFlt`, `ht_asFlt`: ranges,
  inclusions and equalities at standard levels, dimensions and heights;
* `eq_asFlt_of_forall`, `counts_asFlt`: the same for the levels outside `1, …, R` and for the
  finitely many counts at the orders `1, …, R`, at once;
* `asMat_abs_le`, `subpower_of_abs_le`: one standard bound on the integral entries makes them
  subpower in the internal world.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Availability
open Module Matrix

/-- A standard natural number in the internal integers. -/
theorem star_natCast_int (n : ℕ) : ∀ᵂ M, (n : ★ ℤ) = ☆((n : ℤ)) := by
  induction n with
  | zero =>
    eventually M =>
    rw [Nat.cast_zero]
    transfer
    simp
  | succ n ih =>
    eventually M =>
    rw [Nat.cast_succ, ‡ih]
    transfer
    simp

/-- A standard integer in the internal integers. -/
theorem star_intCast (t : ℤ) : ∀ᵂ M, (t : ★ ℤ) = ☆t := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg t
  · eventually M =>
    rw [Int.cast_natCast, ‡(star_natCast_int n)]
  · eventually M =>
    rw [Int.cast_neg, Int.cast_natCast, ‡(star_natCast_int n)]
    transfer
    simp

/-- A standard natural number in the internal natural numbers. -/
theorem star_natCast_nat (n : ℕ) : ∀ᵂ M, (n : ★ ℕ) = ☆n := by
  induction n with
  | zero =>
    eventually M =>
    rw [Nat.cast_zero]
    transfer
    simp
  | succ n ih =>
    eventually M =>
    rw [Nat.cast_succ, ‡ih]
    transfer
    simp

section Entries

/-- A standard bound on the entries of an integral matrix holds for its internal entries. -/
theorem asMat_abs_le (N : ℕ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (A : iMat ℤ I J),
    ☆(∀ a b, |A a b| ≤ N) → ∀ a b, |asMat ℤ I J A a b| ≤ (N : ★ ℤ) := by
  eventually M =>
  intro I J _ _ A h a b
  rw [asMat_apply, ‡(star_natCast_int N)]
  transfer [h]
  exact h _ _

/-- Integral entries bounded by a standard number are subpower. -/
theorem subpower_of_abs_le [M : World] [Arith M] {k : ★ ℝ} (hk : Huge k) {D E : Type}
    {f : Matrix E D (★ ℤ)} {N : ℕ} (h : ∀ a b, |f a b| ≤ (N : ★ ℤ)) :
    MaxEntry (Subpower k) (f.map zReal) := by
  intro a b
  let g : ★ ℤ →+*o ★ ℝ := ⟨zReal, NumFacts.monoZR.monotone⟩
  have h1 : |g (f a b)| ≤ (N : ★ ℝ) := by
    rw [← map_abs]
    simpa using g.monotone' (h a b)
  exact (Limited.of_abs_le (Limited.natCast N) h1).abs.subpower hk

end Entries

section Flags

/-- The complex chart of an internal integral matrix is the internal complex matrix. -/
theorem complexChart_asMat : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] (A : iMat ℤ I J),
    complexChart (asMat ℤ I J A) = asMat ℂ I J ✧(A.map (Int.cast : ℤ → ℂ)) := by
  eventually M =>
  intro I J _ _ A
  unfold complexChart
  rw [‡(asMat_algebraMap ℤ ℝ) I J A, ‡(asMat_algebraMap ℝ ℂ) I J _]
  congr 1
  transfer
  ext a b
  simp

/-- Pulling back by the complex chart commutes with the transfer. -/
theorem pull_asFlt : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Fintype J]
    (A : iMat ℤ I J) (G : iFlt ℂ I),
    FlagInterpolation.pull (complexChart (asMat ℤ I J A)) (asFlt ℂ I G) =
      asFlt ℂ J ✧(FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) G) := by
  eventually M =>
  intro I J _ _ _ _ A G
  obtain ⟨B, hB⟩ : ∃ B : iMat ℂ I J, B = ✧(A.map (Int.cast : ℤ → ℂ)) := ⟨_, rfl⟩
  rw [‡(complexChart_asMat) I J A, ← hB, ‡(asFlt_pull ℂ) I J B G]
  congr 1
  rw [hB]
  transfer
  rfl

/-- A standard range of a filtration holds for its transfer. -/
theorem fits_asFlt (n : ℕ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F : iFlt ℂ I),
    ☆(FlagInterpolation.Fits n F) → FlagInterpolation.Fits n (asFlt ℂ I F) := by
  eventually M =>
  intro I _ _ F h
  refine ((‡(asFlt_fits ℂ) I F n).2 ?_).1
  rw [‡(star_natCast_nat n)]
  transfer [h]
  exact h

/-- An inclusion at a standard level holds for the transfer. -/
theorem le_asFlt (t : ℤ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F G : iFlt ℂ I),
    ☆(F t ≤ G t) → asFlt ℂ I F t ≤ asFlt ℂ I G t := by
  eventually M =>
  intro I _ _ F G h
  rw [asFlt_apply, asFlt_apply, ‡(asSub_le ℂ) I _ _, ‡(star_intCast t)]
  transfer [h]
  exact h

/-- An equality at a standard level holds for the transfer. -/
theorem eq_asFlt (t : ℤ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F G : iFlt ℂ I),
    ☆(F t = G t) → asFlt ℂ I F t = asFlt ℂ I G t := by
  eventually M =>
  intro I _ _ F G h
  rw [asFlt_apply, asFlt_apply, ‡(asSub_eq ℂ) I _ _, ‡(star_intCast t)]
  transfer [h]
  exact h

/-- A standard equality at every level outside `1, …, R` holds for the transfers at those
levels. -/
theorem eq_asFlt_of_forall (R : ℕ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F G : iFlt ℂ I),
    ☆(∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → F t = G t) →
      ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → asFlt ℂ I F t = asFlt ℂ I G t := by
  eventually M =>
  intro I _ _ F G h t ht
  rw [asFlt_apply, asFlt_apply, ‡(asSub_eq ℂ) I _ _]
  have hR := ‡(star_natCast_int R)
  have ht' : (t : ★ ℤ) ≤ 0 ∨ ((R : ℕ) : ★ ℤ) < (t : ★ ℤ) := by
    rcases ht with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rw [hR] at ht'
  transfer [h, ht']
  exact h _ ht'

/-- The dimension at a standard level is the internal dimension. -/
theorem finrank_asFlt (t : ℤ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F : iFlt ℂ I),
    (finrank (★ ℂ) (asFlt ℂ I F t) : ★ ℕ) = ☆(finrank ℂ (F t)) := by
  eventually M =>
  intro I _ _ F
  rw [asFlt_apply, ‡(asSub_finrank ℂ) I _, ‡(star_intCast t)]
  transfer
  rfl

/-- A standard count of dimensions at standard levels holds for the transfers. -/
theorem count_asFlt (a b : ℕ) (s t : ℤ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I]
    [Finite J] (F : iFlt ℂ I) (G : iFlt ℂ J),
    ☆(a + finrank ℂ (F s) ≤ b + finrank ℂ (G t)) →
      a + finrank (★ ℂ) (asFlt ℂ I F s) ≤ b + finrank (★ ℂ) (asFlt ℂ J G t) := by
  eventually M =>
  intro I J _ _ _ _ F G h
  have h₁ := ‡(finrank_asFlt s) I F
  have h₂ := ‡(finrank_asFlt t) J G
  have ha := ‡(star_natCast_nat a)
  have hb := ‡(star_natCast_nat b)
  have : ((a + finrank (★ ℂ) (asFlt ℂ I F s) : ℕ) : ★ ℕ) ≤
      ((b + finrank (★ ℂ) (asFlt ℂ J G t) : ℕ) : ★ ℕ) := by
    push_cast
    rw [h₁, h₂, ha, hb]
    transfer [h]
    exact h
  exact_mod_cast this

/-- `count_asFlt` at one of finitely many standard pairs of levels. -/
theorem count_asFlt_at {R : ℕ} (a b : Fin R → ℕ) (s t : Fin R → ℤ) (j : Fin R) :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (F : iFlt ℂ I) (G : iFlt ℂ J),
      ☆(∀ j : Fin R, a j + finrank ℂ (F (s j)) ≤ b j + finrank ℂ (G (t j))) →
        a j + finrank (★ ℂ) (asFlt ℂ I F (s j)) ≤ b j + finrank (★ ℂ) (asFlt ℂ J G (t j)) := by
  eventually M =>
  intro I J _ _ _ _ F G h
  refine ‡(count_asFlt (a j) (b j) (s j) (t j)) I J F G ?_
  transfer [h]
  exact h j

/-- Finitely many standard counts of dimensions hold for the transfers at once. -/
theorem counts_asFlt {R : ℕ} (a b : Fin R → ℕ) (s t : Fin R → ℤ) :
    ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (F : iFlt ℂ I) (G : iFlt ℂ J),
      ☆(∀ j : Fin R, a j + finrank ℂ (F (s j)) ≤ b j + finrank ℂ (G (t j))) →
        ∀ j : Fin R, a j + finrank (★ ℂ) (asFlt ℂ I F (s j)) ≤
          b j + finrank (★ ℂ) (asFlt ℂ J G (t j)) := by
  filter_upwards [Filter.eventually_all.2 fun j => count_asFlt_at a b s t j] with M h
  intro _ I J _ _ _ _ F G hc j
  exact h j I J F G hc

/-- The height of a filtration in a standard range is the internal height. -/
theorem ht_asFlt (n : ℕ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F : iFlt ℂ I),
    ☆(FlagInterpolation.Fits n F) →
      (FlagInterpolation.ht (asFlt ℂ I F) : ★ ℤ) = ☆(FlagInterpolation.ht F) := by
  eventually M =>
  intro I _ _ F h
  have hf := ‡(fits_asFlt n) I F h
  have ha : ☆(Antitone F) := by
    transfer [h]
    exact h.anti
  exact ‡(asFlt_ht ℂ) I F ha ⟨hf.anti, ⟨_, hf.lo⟩, ⟨_, hf.hi⟩⟩

end Flags

end
end SectionConjecture.LogBound.JointPlan.Centres
