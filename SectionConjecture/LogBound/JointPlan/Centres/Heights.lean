import SectionConjecture.LogBound.RankTests.Charge

/-!
# Heights from the dimensions of the levels

Lemma 17.1 (`lem:table`, trrank 289–304). The induced flag lengths are computed level by level:
the tape of a row before the jets, and the dormant tape, have at each level the kernel level and
a space of parameters. The height is then the height of the kernel tape plus the dimensions of
the parameter spaces at the positive levels (`ht_eq_add_of_finrank`). Parameters with levels
`lev b` contribute `∑ b, lev b` (`sum_card_levels`). For the length with both sets of weights
this gives `gross_eq_add_of_finrank`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds FlagInterpolation Module

variable {K : Type} [Field K] {D L : Type} [Fintype D] [Fintype L]

/-- **The height from the level dimensions.** If every level of `F` has `π t` more dimensions
than the level of `G`, and all `c` extra dimensions are present at the nonpositive levels, then
the height of `F` exceeds that of `G` by the sum of `π` over the positive levels. -/
theorem ht_eq_add_of_finrank {n : ℕ} {F : Tape K D} {G : Tape K L} (hF : Fits n F)
    (hG : Fits n G) (π : ℤ → ℕ) (c : ℕ) (hcard : Fintype.card D = Fintype.card L + c)
    (hπ : ∀ t, finrank K (F t) = finrank K (G t) + π t) (hlo : ∀ t ≤ 0, π t = c) :
    ht F = ht G + ∑ t ∈ Finset.Icc 1 (n : ℤ), (π t : ℤ) := by
  rw [hF.ht_cuts, hG.ht_cuts, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, hcard]
  have htop : π ((n : ℤ) + 1) = 0 := by
    have h := hπ ((n : ℤ) + 1)
    rw [hF.bot (by omega), hG.bot (by omega), finrank_bot, finrank_bot] at h
    omega
  have hsplit : ∀ f : ℤ → ℤ, ∑ p ∈ Finset.Ico (-(n : ℤ)) (n + 1), f p =
      ∑ p ∈ Finset.Ico (-(n : ℤ)) 0, f p + ∑ p ∈ Finset.Ico (0 : ℤ) n, f p + f n := by
    intro f
    have hI : Finset.Ico (-(n : ℤ)) (n + 1) =
        insert (n : ℤ) (Finset.Ico (-(n : ℤ)) 0 ∪ Finset.Ico 0 n) := by
      ext p
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]
      omega
    rw [hI, Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_left.2 fun p hp hq => by
        rw [Finset.mem_Ico] at hp hq
        omega), add_comm]
  have hsum : ∑ p ∈ Finset.Ico (-(n : ℤ)) (n + 1), (finrank K (F (p + 1)) : ℤ) =
      ∑ p ∈ Finset.Ico (-(n : ℤ)) (n + 1), (finrank K (G (p + 1)) : ℤ) +
        ∑ p ∈ Finset.Ico (-(n : ℤ)) (n + 1), (π (p + 1) : ℤ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [hπ]; push_cast; ring
  have hneg : ∑ p ∈ Finset.Ico (-(n : ℤ)) 0, (π (p + 1) : ℤ) = n * c := by
    rw [Finset.sum_congr rfl fun p hp => by
      rw [hlo (p + 1) (by rw [Finset.mem_Ico] at hp; omega)], Finset.sum_const, Int.card_Ico]
    simp
  have hpos : ∑ p ∈ Finset.Ico (0 : ℤ) n, (π (p + 1) : ℤ) =
      ∑ t ∈ Finset.Icc 1 (n : ℤ), (π t : ℤ) := by
    have hI : Finset.Icc 1 (n : ℤ) = (Finset.Ico (0 : ℤ) n).map (addRightEmbedding 1) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico, addRightEmbedding_apply]
      constructor
      · intro h
        exact ⟨t - 1, by omega, by omega⟩
      · rintro ⟨p, hp, rfl⟩
        omega
    rw [hI, Finset.sum_map]
    rfl
  rw [hsum, hsplit (fun p => (π (p + 1) : ℤ)), hneg, hpos, htop]
  push_cast
  ring

/-- Parameters at the levels `lev b` with `lev b ≤ n`: the number at or above each positive
level, summed over the positive levels, is the sum of the levels. -/
theorem sum_card_levels {B : Type} [Fintype B] (lev : B → ℕ) {n : ℕ} (hn : ∀ b, lev b ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ),
      ((Finset.univ.filter fun b => t ≤ (lev b : ℤ)).card : ℤ) = ∑ b, (lev b : ℤ) := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.Icc 1 (n : ℤ)).filter (fun t => t ≤ (lev b : ℤ)) = Finset.Icc 1 (lev b : ℤ) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := hn b
    omega
  rw [this, Int.card_Icc]
  omega

variable {L' : Type} [Fintype L']

/-- **The length with both sets of weights from the level dimensions.** The active and dormant
tapes `F`, `G` of a row exceed the kernel tapes `Fk`, `Gk` by the parameter dimensions `πa`, `πd`.
Then the length of the row is the kernel length, plus the change in the marker term, plus the
weighted parameter dimensions at the positive levels. -/
theorem gross_eq_add_of_finrank {n : ℕ} (w : D → ℝ) (m : L → ℝ) (r η : ℝ)
    {F G : Tape K D} {Fk Gk : Tape K L} (hF : Fits n F) (hG : Fits n G) (hFk : Fits n Fk)
    (hGk : Fits n Gk) (πa πd : ℤ → ℕ) (c : ℕ) (hcard : Fintype.card D = Fintype.card L + c)
    (ha : ∀ t, finrank K (F t) = finrank K (Fk t) + πa t) (hal : ∀ t ≤ 0, πa t = c)
    (hd : ∀ t, finrank K (G t) = finrank K (Gk t) + πd t) (hdl : ∀ t ≤ 0, πd t = c) :
    RankTests.gross w F G r η = RankTests.gross m Fk Gk r η +
      2 * (∑ j, (r - w j) - ∑ l, (r - m l)) +
      2 * (η * ∑ t ∈ Finset.Icc 1 (n : ℤ), (πa t : ℝ) +
        (1 - η) * ∑ t ∈ Finset.Icc 1 (n : ℤ), (πd t : ℝ)) := by
  unfold RankTests.gross
  rw [ht_eq_add_of_finrank hF hFk πa c hcard ha hal, ht_eq_add_of_finrank hG hGk πd c hcard hd hdl]
  push_cast
  ring

end
end SectionConjecture.LogBound.JointPlan.Centres
