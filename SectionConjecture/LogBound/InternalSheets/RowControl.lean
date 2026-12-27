import SectionConjecture.LogBound.InternalSheets.PivotBound
import SectionConjecture.LogBound.InternalSheets.BankFormat
import SectionConjecture.LogBound.TorusLevels.PreparedTrace

/-!
# The numerical estimates on the negative rows

Lemma 22.4(b), trmean 277–313 and trmark 437–479. Normalize the
logarithmic bounds by the same temperature as the signed row.
The two occurrences of the gate bound account for the square
in the estimate for a block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Pairing Pivot
open PriceRows MarkedCatalogue
open scoped Classical

variable {X α : Type} [Fintype X] {bank : Scored.Bank X}
    {k D N : ℝ} {hk : 2 ≤ k} {b j : ℕ}

/-- A single parameter for the format of the bank and the five contributions
to the scaled log norm of the block. -/
def rowControl (N A : ℝ) : ℝ := max (N ^ 2) (5 * A)

/-- Gather the coefficient, two gates, score and wire product on the
scale of the signal. The same parameter pays for the score alone. -/
theorem rowControl_size (d : Level) (N : ℝ) {a Γ ω σ A : ℝ}
    (hA : 0 ≤ A) (hΓ : 0 ≤ Γ) (hω : 0 ≤ ω)
    (ha : a ≤ Real.exp (A * d.R / d.lam))
    (hg : Γ ≤ Real.exp (A * d.R / d.lam))
    (hw : ω ≤ Real.exp (A * d.R / d.lam))
    (hs : σ ≤ A * d.R / d.lam) :
    a * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (d.R * rowControl N A / d.lam) ∧
    d.lam * σ ≤ d.R * rowControl N A := by
  let u := A * d.R / d.lam
  have he : 5 * A ≤ rowControl N A := le_max_right _ _
  have h₅ : 5 * u ≤ d.R * rowControl N A / d.lam := by
    calc
      _ = d.R * (5 * A) / d.lam := by dsimp [u]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he d.R_pos.le)
        d.lam_pos.le
  constructor
  · calc
      _ ≤ Real.exp u * Real.exp u ^ 2 * (Real.exp u * Real.exp u) := by
        exact mul_le_mul
          (mul_le_mul ha (pow_le_pow_left₀ hΓ hg 2) (sq_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul (Real.exp_le_exp.mpr hs) hw hω (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le hω) (by positivity)
      _ = Real.exp (5 * u) := by
        simp only [sq, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr h₅
  · rw [mul_comm d.lam, ← le_div_iff₀ d.lam_pos]
    have hu : 0 ≤ u := div_nonneg (mul_nonneg hA d.R_pos.le) d.lam_pos.le
    exact hs.trans ((show u ≤ 5 * u by linarith).trans h₅)

/-- Enlarge a scaled bound for the gates, wire and score by a fixed
amount depending only on the maximum number of leaves. -/
def rowRate (n : ℕ) (A : ℝ) : ℝ :=
  max A (Real.log (1 + (n : ℝ) ^ 2 * (n.factorial : ℝ) * (1 + n)))

private theorem rate_mono (d : Level) {A : ℝ} (n : ℕ) :
    A * d.R / d.lam ≤ rowRate n A * d.R / d.lam :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) d.R_pos.le) d.lam_pos.le

/-- The coefficient of the scalar pivot is paid for at every level,
including the smallest permitted ratio of radius to temperature. -/
theorem coef_le_rowRate (d : Level) (u v : Term α) (q A : ℝ) {n : ℕ}
    (hn : u.size + v.size ≤ n) :
    coef (Branch.compile u) (SignalTerms.scores 1 (-q) (Branch.compile v)) ≤
      Real.exp (rowRate n A * d.R / d.lam) := by
  let c := (n : ℝ) ^ 2 * (n.factorial : ℝ) * (1 + n)
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : Real.log (1 + c) ≤ rowRate n A := le_max_right _ _
  have h₀ : 0 ≤ rowRate n A := (Real.log_nonneg (by linarith : 1 ≤ 1 + c)).trans hc'
  have ht : d.lam ≤ d.R := by
    have := (le_div_iff₀ d.k_pos).mp (show d.lam ≤ 2 * d.R / d.k by
      rw [mul_div_assoc]; exact d.lam_le)
    nlinarith only [this, mul_le_mul_of_nonneg_left d.k_ge d.lam_pos.le]
  calc
    _ ≤ c := by
      refine (coef_compile_le u v q).trans ?_
      dsimp [c]
      have h := Nat.factorial_le hn
      gcongr
    _ ≤ 1 + c := by linarith
    _ = Real.exp (Real.log (1 + c)) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hc'.trans ((le_div_iff₀ d.lam_pos).mpr
      (mul_le_mul_of_nonneg_left ht h₀)))

/-- The four numerical inputs of `SignedSamples.fibre_of_gates` at a
common level. The trace bound is fixed before the choice of marks.
The coefficient is bounded here from the number of leaves alone. -/
theorem fit_of_heated {g : ℕ} (R : TraceRows.Region g)
    {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (u v : Term α) (q : ℝ) (z : VolumeData) (hz : z.t = (units hk b j).lam)
    (ht : bank.Heated (units hk b j) N) (hX : BankSize k b j D X)
    (hD : 8 * D + 2 ≤ N) {n : ℕ} (hn : u.size + v.size ≤ n) (hn' : (n : ℝ) + 2 ≤ N)
    {Γ ω σ A : ℝ} (hA : 0 ≤ A) (hΓ : 0 ≤ Γ) (hω : 0 ≤ ω)
    (hg : Γ ≤ Real.exp (A * (units hk b j).R / (units hk b j).lam))
    (hw : ω ≤ Real.exp (A * (units hk b j).R / (units hk b j).lam))
    (hs : σ ≤ A * (units hk b j).R / (units hk b j).lam) :
    let d := units hk b j
    let B := Branch.compile u
    let δ := SignalTerms.scores 1 (-q) (Branch.compile v)
    let E := rowControl N (rowRate n A)
    Format bank (Stack.Window.Rows B δ) (Stack.Window.Cols B δ) z (d.k / 2) d.R E ∧
    coef B δ * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (d.R * E / d.lam) ∧
    d.lam * σ ≤ d.R * E ∧
    3 * E + E ^ 3 ≤ (TraceBounds.ofControl R hC hc E).cost := by
  have hsize : (u.size + v.size : ℝ) + 2 ≤ N :=
    (add_le_add_left (show (u.size + v.size : ℝ) ≤ n by exact_mod_cast hn) 2).trans hn'
  have hf := format_of_heated u v q ht hX hD hsize
    (show N ^ 2 ≤ rowControl N (rowRate n A) from le_max_left _ _) z hz
  have h := rate_mono (A := A) (units hk b j) n
  obtain ⟨hb, hp⟩ := rowControl_size (units hk b j) N
    (hA.trans (show A ≤ rowRate n A from le_max_left _ _)) hΓ hω
    (coef_le_rowRate _ u v q A hn) (hg.trans (Real.exp_le_exp.mpr h))
    (hw.trans (Real.exp_le_exp.mpr h)) (hs.trans h)
  exact ⟨hf, hb, hp, TraceBounds.cost_le_ofControl R hC hc hf.size le_rfl⟩

end
end SectionConjecture.LogBound.InternalSheets
