import SectionConjecture.LogBound.SeedEstimates.NodeFrame

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open Filter Topology Metric

variable {α : Type} {m n : ℕ}

/-- The minor of the step `p` of `f Φ` on the rows `τ`. -/
def stepMinor (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (p : ℤ) (τ : StepIx e p → Fin n) (y : α) (s : ℂ) : ℂ :=
  ((stepBlock f Φ e σ p y s).submatrix τ id).det

/-- The `k`-th Taylor coefficient at `0`. -/
def coeffAt (g : ℂ → ℂ) (k : ℕ) : ℂ := iteratedDeriv k g 0 / k.factorial

/-- The value at the centre of the projection of the step `p`, read off the leading
coefficients: `Q_p(y, 0) i l` is the order-`a p` coefficient of the minor with row `l`
replaced by `i`, divided by that of the selected minor (Cramer). In de Rham frames these are
algebraic. -/
def stepProj0 (f : Matrix (Fin n) (Fin m) ℂ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (ρ : ∀ p, StepIx e p → Fin n) (a : ℤ → ℕ) (p : ℤ)
    (y : α) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i (l : StepIx e p) =>
      coeffAt (stepMinor f Φ e σ p (Function.update (ρ p) l i) y) (a p) /
        coeffAt (stepMinor f Φ e σ p (ρ p) y) (a p)) * rowSel (ρ p)

/-- **The saturated frame from order tests** (N2; addendum (M3), `prop:disks` (D5),
`rem:beyond`). On the good locus the lower Taylor coefficients of the step minors vanish
identically, the selected leading coefficients and the leading coefficient of the full minor are
bounded below on `W`, and the fixed vectors are independent after projection at the centre.
Then one shrink gives the hypotheses of `saturate` with constants depending only on
`r, C, F, A, b, c, c_v, v, m, n`, and the saturated frame at the centre is explicit. -/
theorem saturate_of_orders (W : Set α) (d : Fin m → ℤ) (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    {r C F : ℝ} (hr : 0 < r) (hΦ : FrameFamilyBounds W d Φ r C)
    (f : α → Matrix (Fin n) (Fin m) ℂ) (hf : ∀ y ∈ W, ∀ i j, ‖f y i j‖ ≤ F)
    (e : Fin n → ℤ) (σ : Fin n → Fin m) (hσ : ∀ j, d (σ j) = e j)
    (ρ : ∀ p, StepIx e p → Fin n) (v : Fin n → Fin n → ℂ)
    (a : ℤ → ℕ) {A : ℕ} (ha : ∀ p, a p ≤ A) (b : ℕ) {c cv : ℝ} (hc : 0 < c) (hcv : 0 < cv)
    (rank : ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r → ∀ p,
      (fullBlock (f y) Φ d p y s).rank ≤ Fintype.card (StepIx e p))
    (order : ∀ y ∈ W, ∀ p (τ : StepIx e p → Fin n), ∀ k < a p,
      iteratedDeriv k (stepMinor (f y) Φ e σ p τ y) 0 = 0)
    (lead : ∀ y ∈ W, ∀ p, c ≤ ‖coeffAt (stepMinor (f y) Φ e σ p (ρ p) y) (a p)‖)
    (fullOrder : ∀ y ∈ W, ∀ k < b,
      iteratedDeriv k (fun s => ((f y * Φ y s).submatrix id σ).det) 0 = 0)
    (fullLead : ∀ y ∈ W, c ≤ ‖coeffAt (fun s => ((f y * Φ y s).submatrix id σ).det) b‖)
    (lower : ∀ y ∈ W, cv ≤ ‖(Matrix.of fun i j =>
      Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i).det‖) :
    ∃ r' C' c₁ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < C' ∧ 0 < c₁ ∧
      ∃ Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ, FrameFamilyBounds W e Ψ r' C' ∧
      (∀ y ∈ W, ∀ i j, Ψ y 0 i j = Matrix.mulVec (stepProj0 (f y) Φ e σ ρ a (e j) y) (v j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' → ∀ i j,
        Ψ y s i j = Matrix.mulVec (stepProj (f y) Φ e σ ρ (e j) y s) (v j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        Shows (push (f y) (push (Φ y s) (std d))) e (Ψ y s)) ∧
      (∀ y ∈ W, ∀ p (x : Fin n → ℂ), x ∈ push (Ψ y 0) (std e) p ↔
        ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, w s ∈ push (f y) (push (Φ y s) (std d)) p) ∧ w 0 = x) ∧
      ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        c₁ * ‖s‖ ^ b ≤ ‖(((Ψ y s)⁻¹ * f y * Φ y s).submatrix id σ).det‖ := by
  sorry

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
