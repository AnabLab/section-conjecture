import SectionConjecture.LogBound.Volume.FixedMesh
import SectionConjecture.LogBound.Scales.Rounding

/-!
# A mesh of bounded size with all strikes on one rational line

`trperiod.tex` l.972–979, `trchoice.tex` l.352–367. The step of the strike mesh can be chosen
in a fixed window `ε / (2 (1 + M)) < h < ε / (1 + M)` so that `R h` is a rational multiple of
`log p`. Then every strike `R q` is a rational multiple of `w log p` for every positive integer
`w`, with the same step for all `w`, and the number of strikes is bounded independently of `R`.

* `Flags.Increment.Mesh.exists_retained_step`: the step, for one `R`.
* `Flags.Increment.Mesh.strikes_of_step`: the strikes of such a step lie on the rational lines.
* `Flags.Increment.Mesh.exists_retained`: the uniform statement, with
  `Qn = ⌊2 M (1 + M) / ε⌋₊ + 1`.
* `Flags.Increment.Mesh.exists_retained_rounded`: the same for the retained powers
  `w = k_i ^ (a / b)` of rounded scales, with a real exponent and `0 < b ≤ depth i`
  (`Scales.Rounded.integral`).
-/

namespace SectionConjecture.LogBound

noncomputable section

namespace Flags.Increment.Mesh

variable {p : ℕ} [hp : Fact p.Prime] {ε M : ℝ}

/-- **The retained step for one `R`.** In the window `ε / (2 (1 + M)) < h < ε / (1 + M)` there
is a step `h` with `R h` a rational multiple of `log p`. The mesh of that step has at most
`⌊2 M (1 + M) / ε⌋₊ + 1` points, counting both endpoints `0` and `⌊M / h⌋₊ h`. -/
theorem exists_retained_step (hε : 0 < ε) (hM : 0 < M) {R : ℝ} (hR : 0 < R) :
    ∃ (h : ℝ) (hh : 0 < h) (hle : h ≤ ε / (1 + M)),
      ε / (2 * (1 + M)) < h ∧ h < ε / (1 + M) ∧
      (ofStep hM hh hle).Q.card ≤ ⌊2 * M * (1 + M) / ε⌋₊ + 1 ∧
      ∃ s : ℚ, R * h = s * Real.log p := by
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have h₁ : 0 < 1 + M := by linarith
  have hlo : 0 < ε / (2 * (1 + M)) := by positivity
  have hw : ε / (2 * (1 + M)) < ε / (1 + M) :=
    div_lt_div_of_pos_left hε h₁ (by linarith)
  obtain ⟨s, hs₁, hs₂⟩ := exists_rat_btwn (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hw hR) hl)
  set h := (s : ℝ) * Real.log p / R with hdef
  have hRh : R * h = s * Real.log p := by
    rw [hdef]
    field_simp
  have hb₁ : ε / (2 * (1 + M)) < h := by
    rw [hdef, lt_div_iff₀ hR, mul_comm]
    exact (div_lt_iff₀ hl).mp hs₁
  have hb₂ : h < ε / (1 + M) := by
    rw [hdef, div_lt_iff₀ hR, mul_comm _ R]
    exact (lt_div_iff₀ hl).mp hs₂
  have hh : 0 < h := hlo.trans hb₁
  refine ⟨h, hh, hb₂.le, hb₁, hb₂, (card_ofStep_le hM hh hb₂.le).trans ?_, s, hRh⟩
  refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
  calc M / h ≤ M / (ε / (2 * (1 + M))) := div_le_div_of_nonneg_left hM.le hlo hb₁.le
    _ = 2 * M * (1 + M) / ε := by field_simp

omit hp in
/-- **The strikes lie on the rational lines.** If `R h` is a rational multiple of `log p`, then
for every positive integer `w`, `R h` and every strike `R q` are rational multiples of
`w log p`. -/
theorem strikes_of_step {M h R : ℝ} {hM : 0 < M} {hh : 0 < h} {hle : h ≤ ε / (1 + M)} {s : ℚ}
    (hs : R * h = s * Real.log p) {w : ℕ} (hw : 0 < w) :
    (∃ r : ℚ, R * h = r * w * Real.log p) ∧
      ∀ q ∈ (ofStep hM hh hle).Q, ∃ r' : ℚ, R * q = r' * w * Real.log p := by
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨⟨s / w, ?_⟩, fun q hq => ?_⟩
  · rw [hs]
    push_cast
    field_simp
  · obtain ⟨i, rfl⟩ := mem_ofStep hq
    refine ⟨i * s / w, ?_⟩
    rw [mul_left_comm, hs]
    push_cast
    field_simp

/-- **A mesh of bounded size with all strikes on one rational line** (question 3(a) of the
review of #545). There is `Qn` such that for every `R > 0` a step `h` in the window
`ε / (2 (1 + M)) < h < ε / (1 + M)` gives a mesh of at most `Qn` points whose strikes `R q`, and
`R h` itself, are rational multiples of `w log p` for every positive integer `w`, with the same
`h` for all `w`. `Qn = ⌊2 M (1 + M) / ε⌋₊ + 1` suffices. -/
theorem exists_retained (p : ℕ) [Fact p.Prime] (hε : 0 < ε) (hM : 0 < M) :
    ∃ Qn : ℕ, ∀ R : ℝ, 0 < R → ∃ (h : ℝ) (hh : 0 < h) (hle : h ≤ ε / (1 + M)),
      ε / (2 * (1 + M)) < h ∧ h < ε / (1 + M) ∧ (ofStep hM hh hle).Q.card ≤ Qn ∧
      ∀ w : ℕ, 0 < w → (∃ r : ℚ, R * h = r * w * Real.log p) ∧
        ∀ q ∈ (ofStep hM hh hle).Q, ∃ r' : ℚ, R * q = r' * w * Real.log p := by
  refine ⟨⌊2 * M * (1 + M) / ε⌋₊ + 1, fun R hR => ?_⟩
  obtain ⟨h, hh, hle, hb₁, hb₂, hc, s, hs⟩ := exists_retained_step (p := p) hε hM hR
  exact ⟨h, hh, hle, hb₁, hb₂, hc, fun w hw => strikes_of_step hs hw⟩

/-- **The retained powers of rounded scales.** The same mesh serves for every
`w = k_i ^ (a / b)` (a real exponent) with `2 ≤ k_i` and `0 < b ≤ depth i`: such a power is a
positive integer (`Scales.Rounded.integral`). -/
theorem exists_retained_rounded (p : ℕ) [Fact p.Prime] (hε : 0 < ε) (hM : 0 < M)
    {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} :
    ∃ Qn : ℕ, ∀ R : ℝ, 0 < R → ∃ (h : ℝ) (hh : 0 < h) (hle : h ≤ ε / (1 + M)),
      ε / (2 * (1 + M)) < h ∧ h < ε / (1 + M) ∧ (ofStep hM hh hle).Q.card ≤ Qn ∧
      ∀ (u : Scales.Rounded K α P) (i a b : ℕ), 2 ≤ u.k i → 0 < b → b ≤ u.depth i →
        (∃ r : ℚ, R * h = r * (u.k i : ℝ) ^ ((a : ℝ) / b) * Real.log p) ∧
        ∀ q ∈ (ofStep hM hh hle).Q,
          ∃ r' : ℚ, R * q = r' * (u.k i : ℝ) ^ ((a : ℝ) / b) * Real.log p := by
  obtain ⟨Qn, hQ⟩ := exists_retained p hε hM
  refine ⟨Qn, fun R hR => ?_⟩
  obtain ⟨h, hh, hle, hb₁, hb₂, hc, hw⟩ := hQ R hR
  refine ⟨h, hh, hle, hb₁, hb₂, hc, fun u i a b hk hb hd => ?_⟩
  obtain ⟨m, hm⟩ := u.integral i a b hb hd
  have hpos : 0 < (u.k i : ℝ) ^ ((a : ℝ) / b) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < u.k i by omega)) _
  rw [hm] at hpos ⊢
  exact hw m (by exact_mod_cast hpos)

end Flags.Increment.Mesh

end

end SectionConjecture.LogBound
