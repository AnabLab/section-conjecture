import SectionConjecture.LogBound.PriceRows.Receiver

/-!
# Column scalars at `p` with prescribed scores

At `p` the receiver's column scalars lie in `ℂ_[p]`, so their absolute values lie in `p^ℚ`,
while a column of score `s` at temperature `t` asks for the value `exp (s / t)` (*p-adic
Schanuel* §8, `VolumeComparison.Test.Scored`). This file gives the scalars:

* `padicRound p x : ℂ_[p]` has `exp x ≤ ‖padicRound p x‖ ≤ exp (x + 1)`, with equality on the
  left whenever `x ∈ ℚ · log p` (`norm_padicRound_le`, `norm_padicRound_of_mem`). These are
  actual elements of `ℂ_[p]`, rational powers of `p` (`exists_norm_eq_rpow`, from the algebraic
  closedness of `ℂ_[p]`).
* `frostScalars p s t c = padicRound p (s c / t)` depends only on the scores and the
  temperature, so it is fixed before the hub lists.
* `scored_frostScalars`: after any embedding `ι` of a `LocalUltralimit`, the scalars are
  `Scored` at `p` with tolerance `t`. `scored_frostScalars_exact`: with tolerance `0` when every
  `score / t` lies in `ℚ · log p`. The latter is the input of `Test.vol_recolor`.
* For the receiver test (`FrostTest.scored`): the temperature is `c.charge b u = weight · tick b`.
  `scored_frost` covers every cloud index `b ≥ 3`, where `tick b ≤ R/k`. `scored_frost_square`
  gives tolerance `0` at the square indices (`b + 1` a square, `RowExtension.squareIndices`),
  for scores in `ℚ · weight · log p` (`score_div_tick_mem`).
* `roundShift p w δ` rounds a real shift onto the grid `ℚ · w · log p` within `δ`
  (`abs_roundShift_sub_le`). It is a fixed map, applied to the raw shifts per replica before the
  hub lists are built.

Scores of both signs and every column (the fills included) are allowed: nothing here depends on
the sign or the column.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Real
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection RowLaws Schanuel.Presentation
open UltrametricAbsoluteValue

attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited Parameters.finite

variable (p : ℕ) [hp : Fact p.Prime]

/-! ### Rational powers of `p` in `ℂ_[p]` -/

theorem norm_natCast_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h : ((p : ℚ_[p]) : ℂ_[p]) = (p : ℂ_[p]) := by
    rw [map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicComplex.coe_natCast]
  rw [← h, PadicComplex.norm_extends', Padic.norm_p]

/-- Every rational power of `p` is the absolute value of an element of `ℂ_[p]`. -/
theorem exists_norm_eq_rpow (q : ℚ) : ∃ z : ℂ_[p], ‖z‖ = (p : ℝ) ^ (q : ℝ) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ (-q.num)) q.pos
  refine ⟨z, ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hn : ‖z‖ ^ q.den = (p : ℝ) ^ (q.num : ℝ) := by
    rw [← norm_pow, hz, norm_zpow, norm_natCast_p, inv_zpow', neg_neg, Real.rpow_intCast]
  rw [← Real.pow_rpow_inv_natCast (norm_nonneg z) q.den_nz, hn, ← Real.rpow_mul hp0.le,
    Rat.cast_def, div_eq_mul_inv]

theorem log_p_pos : 0 < log (p : ℝ) :=
  log_pos (by exact_mod_cast hp.out.one_lt)

/-- The exponent of `padicRound p x`: `x / log p` if it is rational, otherwise the rational
`⌈p x / log p⌉ / p` just above it. -/
def roundExp (x : ℝ) : ℚ :=
  open Classical in
  if h : ∃ q : ℚ, x = q * log p then h.choose else (⌈p * x / log p⌉ : ℚ) / p

omit hp in
theorem roundExp_of_mem {x : ℝ} (h : ∃ q : ℚ, x = q * log p) :
    (roundExp p x : ℝ) * log p = x := by
  classical
  rw [roundExp, dite_eq_left h]
  exact h.choose_spec.symm

theorem roundExp_spec (x : ℝ) :
    x ≤ (roundExp p x : ℝ) * log p ∧ (roundExp p x : ℝ) * log p ≤ x + 1 := by
  classical
  by_cases h : ∃ q : ℚ, x = q * log p
  · rw [roundExp_of_mem p h]
    exact ⟨le_rfl, by linarith⟩
  · have hl := log_p_pos p
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    have hlp : log (p : ℝ) ≤ p := (log_le_sub_one_of_pos hp0).trans (by linarith)
    rw [roundExp, dite_eq_right h]
    push_cast
    set y := (p : ℝ) * x / log p
    have hy : y * log p / p = x := by
      simp only [y]
      field_simp
    have h1 := Int.le_ceil y
    have h2 := Int.ceil_lt_add_one y
    constructor
    · calc x = y * log p / p := hy.symm
        _ ≤ ⌈y⌉ * log p / p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hl.le) hp0.le
        _ = ⌈y⌉ / p * log p := by ring
    · calc (⌈y⌉ : ℝ) / p * log p ≤ (y + 1) / p * log p :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2.le hp0.le) hl.le
        _ = x + log p / p := by rw [← hy]; ring
        _ ≤ x + 1 := by linarith [(div_le_one hp0).2 hlp]

/-- An element of `ℂ_[p]` of absolute value about `exp x`. -/
def padicRound (x : ℝ) : ℂ_[p] :=
  (exists_norm_eq_rpow p (roundExp p x)).choose

theorem norm_padicRound (x : ℝ) :
    ‖padicRound p x‖ = exp ((roundExp p x : ℝ) * log p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [padicRound, (exists_norm_eq_rpow p (roundExp p x)).choose_spec, Real.rpow_def_of_pos hp0,
    mul_comm]

theorem norm_padicRound_le (x : ℝ) :
    exp x ≤ ‖padicRound p x‖ ∧ ‖padicRound p x‖ ≤ exp (x + 1) := by
  rw [norm_padicRound]
  exact ⟨exp_le_exp.2 (roundExp_spec p x).1, exp_le_exp.2 (roundExp_spec p x).2⟩

theorem norm_padicRound_of_mem {x : ℝ} (h : ∃ q : ℚ, x = q * log p) :
    ‖padicRound p x‖ = exp x := by
  rw [norm_padicRound, roundExp_of_mem p h]

theorem padicRound_ne_zero (x : ℝ) : padicRound p x ≠ 0 := fun h0 =>
  (exp_pos x).not_ge (by simpa [h0] using (norm_padicRound_le p x).1)

/-! ### Scored column scalars -/

/-- The column scalars at `p` for the scores `s` at temperature `t`. They depend only on `s`
and `t`. -/
def frostScalars {C : Type} (s : C → ℝ) (t : ℝ) : C → ℂ_[p] :=
  fun c => padicRound p (s c / t)

variable [HasFullValueGroup] {I : Type} {U : Ultrafilter I} (D : LocalUltralimit p U)
  {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K] (T : VolumeComparison.Test M Y Q C J K)

/-- **The column scalars are scored at `p`**, with tolerance the temperature. -/
theorem scored_frostScalars {t ε : ℝ} (ht : 0 < t) (hε : t ≤ ε) :
    T.Scored (.frost .full) t ε (D.ι ∘ frostScalars p T.score t) where
  nonzero c h := by
    have h' := D.norm_const (frostScalars p T.score t c)
    have h0 : D.ι (frostScalars p T.score t c) = 0 := h
    rw [h0, AbsoluteValue.map_zero] at h'
    exact padicRound_ne_zero p _ (norm_eq_zero.1 h'.symm)
  bound c := by
    change |t * log (ν (D.ι (frostScalars p T.score t c))) - T.score c| ≤ ε
    rw [D.norm_const, frostScalars, norm_padicRound, log_exp]
    obtain ⟨h1, h2⟩ := roundExp_spec p (T.score c / t)
    have e : t * (T.score c / t) = T.score c := mul_div_cancel₀ _ ht.ne'
    have a1 := mul_le_mul_of_nonneg_left h1 ht.le
    have a2 := mul_le_mul_of_nonneg_left h2 ht.le
    rw [e] at a1
    rw [mul_add, mul_one, e] at a2
    rw [abs_le]
    constructor <;> linarith

/-- **Exact scores**: tolerance `0` when every `score / t` lies in `ℚ · log p`. -/
theorem scored_frostScalars_exact {t : ℝ} (ht : 0 < t)
    (hq : ∀ c, ∃ q : ℚ, T.score c / t = q * log p) :
    T.Scored (.frost .full) t 0 (D.ι ∘ frostScalars p T.score t) where
  nonzero := (scored_frostScalars p D T ht le_rfl).nonzero
  bound c := by
    change |t * log (ν (D.ι (frostScalars p T.score t c))) - T.score c| ≤ 0
    rw [D.norm_const, frostScalars, norm_padicRound_of_mem p (hq c), log_exp,
      mul_div_cancel₀ _ ht.ne', sub_self, abs_zero]

/-! ### The receiver test -/

omit hp [HasFullValueGroup] in
/-- At a square index `b + 1 = m²` the temperature is `weight / m`, so a score in
`ℚ · weight · log p` gives `score / temperature ∈ ℚ · log p`. -/
theorem score_div_tick_mem {b : ℕ} (hb : IsSquare (b + 1)) {w s : ℝ} (hw : w ≠ 0)
    (hs : ∃ r : ℚ, s = r * w * log p) : ∃ q : ℚ, s / (w * tick b) = q * log p := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨r, rfl⟩ := hs
  have hm0 : (m : ℝ) ≠ 0 := by
    rintro h
    have : m = 0 := by exact_mod_cast h
    subst this
    simp at hm
  refine ⟨r * m, ?_⟩
  unfold VolumeComparison.tick
  rw [Nat.succ_eq_add_one, hm, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
  push_cast
  field_simp

omit [HasFullValueGroup] in
theorem tick_le_half {b : ℕ} (hb : 3 ≤ b) : tick b ≤ 1 / 2 := by
  have h4 : (4 : ℝ) ≤ (b.succ : ℝ) := by
    have : 4 ≤ b.succ := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ≤ √(b.succ : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  unfold VolumeComparison.tick
  rw [one_div]
  exact inv_anti₀ two_pos h2

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} {a : Suite hk b j} {c : Parameters} {u : c.Λ}
  {pool : Fountain p}

omit [HasFullValueGroup] in
/-- From the cloud index `3` on, the temperature at the receiver is at most the tolerance of
`FrostTest.scored`. -/
theorem charge_le_tolerance (hb : 3 ≤ b) :
    c.charge b u ≤ c.weight u * ((units hk b j).R / k) := by
  have h := one_le_signal hk j
  have ht := tick_le_half hb
  exact mul_le_mul_of_nonneg_left (by linarith) (c.positive u).le

/-- **`FrostTest.scored`** for the scalars `frostScalars`, at every cloud index `b ≥ 3`. -/
theorem scored_frost (hb : 3 ≤ b) (v : Fin a.n) :
    (a.T v).Scored (.frost .full) (c.charge b u) (c.weight u * ((units hk b j).R / k))
      (pool.deluge.ι ∘ frostScalars p (a.T v).score (c.charge b u)) :=
  scored_frostScalars p pool.deluge (a.T v) (c.charge_pos b u) (charge_le_tolerance hb)

/-- **Exact scores at the square indices**: tolerance `0` if `b + 1` is a square and every
score of the receiver lies in `ℚ · weight · log p`. -/
theorem scored_frost_square (hb : IsSquare (b + 1)) (v : Fin a.n)
    (hs : ∀ x, ∃ r : ℚ, (a.T v).score x = r * c.weight u * log p) :
    (a.T v).Scored (.frost .full) (c.charge b u) 0
      (pool.deluge.ι ∘ frostScalars p (a.T v).score (c.charge b u)) :=
  scored_frostScalars_exact p pool.deluge (a.T v) (c.charge_pos b u)
    fun x => score_div_tick_mem p hb (c.positive u).ne' (hs x)

/-! ### Rounding the shifts onto the grid -/

/-- The number of grid points per unit `w log p` used by `roundShift`. -/
def shiftDen (w δ : ℝ) : ℕ := ⌈w * log p / δ⌉₊ + 1

/-- The rational coordinate of `roundShift`. -/
def shiftExp (w δ x : ℝ) : ℚ :=
  (⌊x / (w * log p) * shiftDen p w δ⌋ : ℚ) / shiftDen p w δ

/-- A real shift rounded down onto the grid `ℚ · w · log p`, with step at most `δ`. -/
def roundShift (w δ x : ℝ) : ℝ := (shiftExp p w δ x : ℝ) * w * log p

omit hp [HasFullValueGroup] in
theorem roundShift_mem (w δ x : ℝ) : ∃ q : ℚ, roundShift p w δ x = q * w * log p :=
  ⟨_, rfl⟩

omit [HasFullValueGroup] in
theorem abs_roundShift_sub_le {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (x : ℝ) :
    |roundShift p w δ x - x| ≤ δ := by
  have hL : 0 < w * log p := mul_pos hw (log_p_pos p)
  set L := w * log p with hLdef
  set n := shiftDen p w δ
  have hn : L / δ < n := by
    simp only [n, shiftDen]
    push_cast
    linarith [Nat.le_ceil (L / δ)]
  have hn0 : (0 : ℝ) < n := (div_pos hL hδ).trans hn
  have hstep : L / n ≤ δ := by
    rw [div_le_iff₀ hn0]
    have := (div_lt_iff₀ hδ).1 hn
    linarith
  set y := x / L * n
  have hr : roundShift p w δ x = (⌊y⌋ : ℝ) / n * L := by
    simp only [roundShift, shiftExp, hLdef]
    push_cast
    ring
  have hx : x = y / n * L := by
    simp only [y]
    field_simp
  have h1 := Int.floor_le y
  have h2 := Int.lt_floor_add_one y
  have hd : roundShift p w δ x - x = ((⌊y⌋ : ℝ) - y) * (L / n) := by
    rw [hr]
    linear_combination (-1 : ℝ) * hx
  rw [hd, abs_le]
  have hLn : 0 < L / n := div_pos hL hn0
  constructor
  · nlinarith
  · nlinarith

end

end SectionConjecture.LogBound.PriceRows
