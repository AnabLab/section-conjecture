import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WindowScheduleOps

/-!
# The two possible dyadic window counts

Proof-PrescribedRows §3, trchoice 351 and Proof-NativePanel §4.
The upper bounds are strict once the two arguments are at least
one. The ratio between the endpoints is four, leaving at most
two powers of two even as the replica and cloud vary.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates

namespace WindowRounding

variable {k S R H θ t x : ℝ} {P m P' m' : ℕ}

/-- Any two upward dyadic roundings agree, including at exact powers. -/
theorem round_unique (h : Round x m) (h' : Round x m') : m = m' := by
  obtain ⟨hm, ⟨i, rfl⟩, hi⟩ := h
  obtain ⟨hm', ⟨j, rfl⟩, hj⟩ := h'
  exact le_antisymm (hi j hm') (hj i hm)

/-- The width and the number of windows are forced by the pair of
roundings. In particular independent calendars at the same parameters
agree at every common valid cloud index. -/
theorem unique (h : Pick k S R H θ t P m) (h' : Pick k S R H θ t P' m') :
    P = P' ∧ m = m' := by
  obtain rfl := round_unique h.round h'.round
  have hm : 0 < m := by obtain ⟨j, hj⟩ := h.round.2.1; rw [hj]; positivity
  exact ⟨Nat.eq_of_mul_eq_mul_right hm (round_unique h.roundN h'.roundN), rfl⟩

theorem round_lt (h : Round x m) (hx : 1 ≤ x) : (m : ℝ) < 2 * x := by
  obtain ⟨i, rfl⟩ := h.2.1
  cases i with
  | zero => simp; linarith
  | succ j =>
    have hj : (↑(2 ^ j : ℕ) : ℝ) < x := by
      by_contra! he
      exact (pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) (Nat.lt_succ_self j)).not_ge
        (h.2.2 j he)
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_left hj (by norm_num)

/-- The number of windows is dyadic because both physical orders are. -/
theorem dyadic (h : Pick k S R H θ t P m) : ∃ j : ℕ, P = 2 ^ j := by
  obtain ⟨i, hi⟩ := h.round.2.1
  obtain ⟨j, hj⟩ := h.roundN.2.1
  rw [hi] at hj
  have hp : 0 < P := Nat.pos_of_ne_zero fun hP => by
    rw [hP, zero_mul] at hj
    exact (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0)) hj.symm
  have hij : i ≤ j := by
    rw [← pow_le_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2), ← hj]
    exact Nat.le_mul_of_pos_left _ hp
  exact ⟨j - i, Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (2 : ℕ) ^ i)
    (hj.trans (Nat.pow_sub_mul_pow 2 hij).symm)⟩

/-- A single open interval, independent of the replica signal and
the cloud temperature. -/
def Options (k S H θ : ℝ) : Set ℕ :=
  {P | (∃ j : ℕ, P = 2 ^ j) ∧ H * k / (2 * θ * S) < P ∧
    (P : ℝ) < 2 * H * k / (θ * S)}

theorem options (h : Pick k S R H θ t P m) (hk : 0 < k) (hS : 0 < S)
    (hH : 0 < H) (hθ : 0 < θ) (ht : 0 < t)
    (hx : 1 ≤ H * R / (t * S)) (hy : 1 ≤ θ * R / (t * k)) :
    P ∈ Options k S H θ := by
  have hs := round_lt h.roundN hx
  rw [Nat.cast_mul] at hs
  have hm := round_lt h.round hy
  refine ⟨dyadic h, ?_, ?_⟩
  · apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg m)
    calc
      _ < H * k / (2 * θ * S) * (2 * (θ * R / (t * k))) :=
        mul_lt_mul_of_pos_left hm (by positivity)
      _ = H * R / (t * S) := by field_simp
      _ ≤ _ := h.lowerN
  · apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg m)
    refine hs.trans_le ?_
    calc
      _ = 2 * H * k / (θ * S) * (θ * R / (t * k)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h.lower (by positivity)

/-- Two adjacent powers cover the options. Neither endpoint is
included, so this also holds at a dyadic endpoint. -/
theorem two (k S H θ : ℝ) :
    ∃ j : ℕ, ∀ P ∈ Options k S H θ, P = 2 ^ j ∨ P = 2 ^ (j + 1) := by
  classical
  by_cases h : ∃ j : ℕ, 2 ^ j ∈ Options k S H θ
  · let j := Nat.find h
    have hj : 2 ^ j ∈ Options k S H θ := Nat.find_spec h
    refine ⟨j, ?_⟩
    rintro _ hP
    obtain ⟨i, rfl⟩ := hP.1
    have hlo : j ≤ i := Nat.find_min' h hP
    have hhi : (2 : ℕ) ^ i < 2 ^ (j + 2) := by
      have he : 2 * H * k / (θ * S) = 4 * (H * k / (2 * θ * S)) := by ring
      have h' := hP.2.2.trans_eq he
      have hu := h'.trans (mul_lt_mul_of_pos_left hj.2.1 (by norm_num : (0:ℝ) < 4))
      rw [pow_add, mul_comm]
      exact_mod_cast hu
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp hhi
    rcases (show i = j ∨ i = j + 1 by omega) with rfl | rfl <;> simp
  · refine ⟨0, ?_⟩
    rintro _ hP
    obtain ⟨i, rfl⟩ := hP.1
    exact (h ⟨i, hP⟩).elim

end WindowRounding
end
end SectionConjecture.LogBound.PriceBounds
