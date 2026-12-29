import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.PriceRows.Receiver

/-!
# Slack at a rounded receiver tuple

Trchoice 108–116. The strict one-quarter cutoff leaves half of every
rounded depth for fixed chart costs. Each linear depth bounds any
fixed threshold uniformly on a band of exponents below one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Arith Filter
open VolumeComparison.PriceSelection

namespace FullRows

/-- The stronger form of the finite-place bound needed by the receiver. -/
theorem half_rounded_of_safe {J K : Type} [Field K] [NumberField K] [Fintype J]
    {e : J → ℕ+} {s : GrowthBudget K e} {S W : J → ℝ} {A k : ℝ}
    {v : Option Nat.Primes} {σ : K →+* completedAt v} {d : Level}
    (hA : 0 < A) (hk : 1 ≤ k) (hS : ∀ j, 0 < S j) (hW : Rounded S A k W)
    (h : RowMean.safe s d S A v σ) (j : J) : s.h v σ j < W j / 2 := by
  have h1 := (div_lt_iff₀ (hS j)).mp ((RowMean.valid hS hA.le h).2.2 j)
  have h0 : (0 : ℝ) ≤ if v = none then 1 else 0 := by split_ifs <;> norm_num
  have h2 : s.h v σ j < S j / (4 * A) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  calc s.h v σ j < S j / (4 * A) := h2
    _ = S j / (2 * A) / 2 := by ring
    _ ≤ W j / 2 := div_le_div_of_nonneg_right (rounded_bounds hA hk hS hW j).1 (by norm_num)

/-- Both the cusp and sampling depths (and separately the ordinary depth)
can use this estimate. The band, constants and cutoff precede the draw. -/
theorem eventually_rounded_linear {a C : ℝ} (ha : a < 1) (hC : 0 < C) (R : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ α ≤ a, R ≤ C * k / (2 * k ^ (α : ℝ)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop (2 * R / C)] with k hk h
  intro α hα
  have hp : 0 < k := by linarith
  have h' := h.trans (Real.rpow_le_rpow_of_exponent_le hk (sub_le_sub_left hα 1))
  rw [Real.rpow_sub hp, Real.rpow_one, div_le_div_iff₀ hC (by positivity)] at h'
  rw [le_div_iff₀ (by positivity)]
  linarith

end FullRows

namespace PriceRows.FrostTest

open JointPlan RowLaws PeriodBounds.ExactCosts
open scoped EmbeddingLaw

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited Parameters.finite

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} {a : Suite hk b j} {c : Parameters}
  {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {pool : Fountain p} {u : c.Λ}
  (F : FrostTest c a pool u)

/-- The tuple of FiveData.receiver_at_witness at the lowered unit. -/
theorem shared_radii {N : ℕ} (slot : a.J → Fin N) (t : UnitGrid.Torus p N) (l : a.J) :
    ‖F.x l * ReceiverRows.restrict slot t l ^ (F.wind l : ℕ)‖ = rad a.e F.W l :=
  (FullRows.norm_swirl F.x (fun i => (F.wind i : ℕ)) slot t l).trans (F.exactRad l)

/-- A common budget test on the selected record supplies the receiver
cutoff for every letter, including its chosen level and lift. -/
theorem shared_half {ω : qbar →+* ℂ_[p]}
    (h : RowMean.safe a.s (units hk b j) a.S (c.weight u) (JointSampling.prime p)
      (ω.comp a.ι)) (l : a.J) :
    a.s.h (JointSampling.prime p) (ω.comp a.ι) l < F.W l / 2 :=
  FullRows.half_rounded_of_safe (zero_lt_one.trans_le F.one) (by linarith)
    (a.bounded ⟨0, a.pos⟩).depth F.rounded h l

theorem shared_deep {α C R : ℝ} (hw : c.weight u = k ^ α) (l : a.J)
    (hS : a.S l = C * k) (hr : R ≤ C * k / (2 * k ^ α)) : R ≤ F.W l := by
  have h := (FullRows.rounded_bounds (zero_lt_one.trans_le F.one) (by linarith)
    (a.bounded ⟨0, a.pos⟩).depth F.rounded l).1
  rw [hS, hw] at h
  exact hr.trans h

end PriceRows.FrostTest
end SectionConjecture.LogBound
end
