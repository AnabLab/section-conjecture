import SectionConjecture.LogBound.RowCost.Total

/-!
# One row allowance for the retained list

Section 23.8, after (23.1)–(23.3), and addendum Lemma 21(e).
The auxiliary conditions can include all replicas. The exponent
loss is fixed before reading any particular charge.
-/

namespace SectionConjecture.LogBound.RowCost

noncomputable section

open Filter Topology Scales Flags

variable {B : Band} {k : ℕ → ℝ} {C : ℝ}

/-- The worst exponent is itself a row exponent at the lower
endpoint of the allowed s interval. -/
theorem extreme (B : Band) :
    B.admits B.upper (1 - B.δ) ∧
      B.δ - B.decay ∈ B.rowExponents B.upper (1 - B.δ) := by
  have h : 0 < B.upper := div_pos B.gamma.1 (by norm_num)
  have hd : 0 < B.δ := div_pos B.positive (by norm_num)
  refine ⟨⟨⟨by unfold Band.lower; linarith, le_rfl⟩, le_rfl, by linarith⟩, ?_⟩
  unfold Band.decay
  rcases le_total (B.lower / 2) (2 * B.lambda₀) with h' | h'
  · rw [min_eq_left h', show B.δ - B.lower / 2 = 1 - B.lower / 2 - (1 - B.δ) by ring]
    simp [Band.rowExponents]
  · rw [min_eq_right h', show B.δ - 2 * B.lambda₀ = 1 - (1 - B.δ) - 2 * B.lambda₀ by ring]
    simp [Band.rowExponents]

/-- Retain a vanishing loss for a uniform bound at fixed list depth.
Initial indices can have their own loss. -/
theorem losses {Q : ℕ → ℝ → Prop} (h₀ : ∀ i, ∃ u, 0 ≤ u ∧ Q i u)
    (h : ∀ u > (0 : ℝ), ∀ᶠ i in atTop, Q i u) :
    ∃ u, Tendsto u atTop (𝓝 0) ∧ ∀ i, 0 ≤ u i ∧ Q i (u i) := by
  classical
  choose v hv using h₀
  have hp (n : ℕ) : 0 < Amplitude.dyadic n := by unfold Amplitude.dyadic; positivity
  obtain ⟨m, -, hm, he⟩ := Amplitude.diagonal (cap := fun i : ℕ => i) tendsto_id
    (P := fun i n => Q i (Amplitude.dyadic n)) fun n => h _ (hp n)
  let u i := Amplitude.dyadic (m i)
  have hu : Tendsto u atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      hm).inv_tendsto_atTop
  refine ⟨fun i => if Q i (u i) then u i else v i, hu.congr' ?_, fun i => ?_⟩
  · exact he.mono fun _ hq => (ite_eq_left hq).symm
  · by_cases hq : Q i (u i)
    · simpa only [ite_eq_left hq] using And.intro (show 0 ≤ u i from (hp _).le) hq
    · simpa only [ite_eq_right hq] using hv i

/-- Numerical bound paid for one price. It allows two window
factors and one additional subpower factor outside the four
place estimates. Fixed multipliers go into C. -/
def amount {k u : ℝ} (x : Input B k u) (C : ℝ) : ℝ :=
  C * ((k ^ B.δ) ^ 2 * k ^ u) * x.total

/-- A single row before specialization of the exponent pair,
height, record count or reduced denominator. -/
theorem allowance (B : Band) (hk : Tendsto k atTop atTop) (hC : 0 ≤ C)
    {Q : ℕ → ℝ → Prop} (h₀ : ∀ i, ∃ u, 0 ≤ u ∧ Q i u)
    (h : ∀ u > (0 : ℝ), ∀ᶠ i in atTop, Q i u) :
    ∃ r : Row B k, ∀ i, ∃ u, 0 ≤ u ∧ Q i u ∧
      (1 ≤ k i → ∀ x : Input B (k i) u, amount x C ≤ r.bound i) := by
  obtain ⟨u, hu, ho⟩ := losses h₀ h
  let r : Row B k :=
    { a := fun _ => B.upper
      s := fun _ => 1 - B.δ
      x := fun _ => B.δ - B.decay
      u := fun i => 3 * u i
      P := fun i => k i ^ B.δ
      coeff := C * 11
      small := by simpa using hu.const_mul 3
      windows := ⟨1, (hk.eventually_ge_atTop 0).mono fun i hi => by
        rw [abs_of_nonneg (Real.rpow_nonneg hi _), one_mul]⟩
      range := Eventually.of_forall fun _ => extreme B }
  refine ⟨r, fun i => ⟨u i, (ho i).1, (ho i).2, fun hi x => ?_⟩⟩
  have hp := zero_lt_one.trans_le hi
  refine (mul_le_mul_of_nonneg_left (x.total_le hi (ho i).1)
    (show 0 ≤ C * ((k i ^ B.δ) ^ 2 * k i ^ u i) by positivity)).trans_eq ?_
  dsimp [Row.bound, r]
  rw [Real.rpow_add hp, Real.rpow_add hp, show (3 : ℝ) * u i = u i + 2 * u i by ring,
    Real.rpow_add hp]
  ring

/-- Addendum `lem:regime`, part (e). The assertion is uniform over
all arithmetic inputs at the given scale. In particular no choice
of a worst entry, or upper bound for the number of replicas, is
required. -/
theorem eventually_small (B : Band) (hk : Tendsto k atTop atTop) (hC : 0 ≤ C)
    {Q : ℕ → ℝ → Prop} (h₀ : ∀ i, ∃ u, 0 ≤ u ∧ Q i u)
    (h : ∀ u > (0 : ℝ), ∀ᶠ i in atTop, Q i u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ u, 0 ≤ u ∧ Q i u ∧
      ∀ x : Input B (k i) u, amount x C < ε := by
  obtain ⟨r, hr⟩ := allowance B hk hC h₀ h
  filter_upwards [(r.vanishes hk).eventually_lt_const hε, hk.eventually_ge_atTop 1]
    with i hi hi'
  obtain ⟨u, hu, hq, hv⟩ := hr i
  exact ⟨u, hu, hq, fun x => (hv hi' x).trans_lt hi⟩

end
end SectionConjecture.LogBound.RowCost
