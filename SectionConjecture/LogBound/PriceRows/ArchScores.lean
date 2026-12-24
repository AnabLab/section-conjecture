import SectionConjecture.LogBound.PriceRows.Infinity

/-!
# The complex test of a block, with exact column scalars

Equations (23.1)–(23.3), §23.8: at the infinite place the column scalars of a mark realise its
column scores exactly. A column of score `s` at temperature `t` has the positive real scalar
`exp (s / t)`, so `t · log |exp (s / t)| = s`, with tolerance `0`. The scalars depend only on the
scores and the temperature, for both signs and every column, the fills included.

* `archScalars`: the scalars `exp (score / t)`.
* `scored_archScalars`: every `VolumeComparison.Test` is scored by them at the infinite place,
  with tolerance `0` (so also with any nonnegative tolerance).
* `archTest`: the `ArchTest` of a block for given angle projections of its marks.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds RowLaws Schanuel.Presentation

/-- The column scalars at the infinite place: exactly `exp (score / t)`. -/
def archScalars {C : Type} (score : C → ℝ) (t : ℝ) : C → ℂ :=
  fun c => (Real.exp (score c / t) : ℂ)

theorem norm_archScalars {C : Type} (score : C → ℝ) (t : ℝ) (c : C) :
    ‖archScalars score t c‖ = Real.exp (score c / t) :=
  Complex.norm_of_nonneg (Real.exp_pos _).le

/-- **The scalars realise the scores exactly at the infinite place.** -/
theorem scored_archScalars {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type} [Field K]
    (T : VolumeComparison.Test M Y Q C J K) {t ε : ℝ} (ht : t ≠ 0) (hε : 0 ≤ ε) :
    T.Scored .arch t ε (archScalars T.score t) where
  nonzero c := by
    rw [archScalars, Complex.ofReal_ne_zero]
    exact (Real.exp_pos _).ne'
  bound c := by
    change |t * Real.log ‖archScalars T.score t c‖ - T.score c| ≤ ε
    rw [norm_archScalars, Real.log_exp, mul_div_cancel₀ _ ht, sub_self, abs_zero]
    exact hε

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ}

/-- The comparison tolerance `R / k` of a block is nonnegative. -/
theorem tolerance_nonneg : 0 ≤ (units hk b j).R / k := by
  have h₁ := (units hk b j).lam_pos
  have h₂ : (units hk b j).lam ≤ 2 * ((units hk b j).R / k) := (units hk b j).lam_le
  linarith

/-- **The complex test of a block.** For given angle projections of the marks, the column
scalars of every mark are `exp (score / λ)` at the tick `λ` of the block; they realise the
scores exactly. -/
def archTest (c : Parameters) (a : Suite hk b j)
    (slots : Fin a.n → Angles c.ordinary c.privateDim (Fintype.card a.J)) : ArchTest c a where
  slots := slots
  w v := archScalars (a.T v).score (units hk b j).lam
  scored v := scored_archScalars (a.T v) (tick_pos b).ne' tolerance_nonneg

/-- Angle projections reading the first coordinates, once the variables fit in the angles. -/
def Angles.first {o d m : ℕ} (h : m ≤ o + d) : Angles o d m where
  slot := Fin.castLEEmb h
  wind _ := 1
  shift _ := 1

end

end SectionConjecture.LogBound.PriceRows
