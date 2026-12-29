import SectionConjecture.LogBound.MovingGates.ChartIncrement
import SectionConjecture.LogBound.MovingGates.LocalRate

/-!
# One complex cost for the arc and common substitutions

Trperiod 815–848 and trchoice 46–60. At a complex embedding the
truncation degree does not enter the price of the positive-degree
coefficients. On the arc use the chart growth and digit bound of
the interpolant. On the common side only the inverse chart and
the geometric cost of the independent coordinates remain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.LocalPrice

open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy)
open Radial Ground

variable {I : Type} [Fintype I] {N : ℕ}

/-- Each unrooted coordinate contributes the same geometric fee. -/
theorem geo_unit_le (hI : Fintype.card I ≤ N) :
    geo (fun _ : I => 1) (fun _ => 1) ≤
      N * geo (fun _ : Unit => 1) (fun _ => 1) := by
  have eq : geo (fun _ : I => 1) (fun _ => 1) =
      Fintype.card I * geo (fun _ : Unit => 1) (fun _ => 1) := by
    simp [geo, rad]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI)
    (geo_nonneg _ (fun _ => one_pos))

/-- Choose N above both the number of unrooted variables and the
dimension of the parameter space of the interpolant. K bounds the
inverse chart and P pays the chart growth and digit bound. -/
def chartCost (p : Nat.Primes) (c N : ℕ) (K P : ℝ) : ℝ :=
  K + N * geo (fun _ : Unit => 1) (fun _ => 1) + archRate p c (N + 2) + P

variable {p : Nat.Primes} {c : ℕ} {k K P : ℝ}

theorem chartCost_nonneg (hK : 0 ≤ K) (hP : 0 ≤ P) : 0 ≤ chartCost p c N K P := by
  have h := geo_nonneg (fun _ : Unit => 1) (h := fun _ => 1) (fun _ => one_pos)
  unfold chartCost archRate
  positivity

variable {F D : Type} [Field F] [Fintype D] {φ : F →+* qbar} {v : Emb qbar}
  {b : ℕ} (U : Rule φ v p b) {C : Airy qbar} {τ : qbar →+* ℂ} {L : ℝ}

/-- Price the input of the arc substitution at any truncation degree.
The growth bound may be polylogarithmic and the dimensions may vary. -/
theorem arc_cost (c n m : ℕ) (hk : 1 ≤ k) (hI : Fintype.card I ≤ N)
    (hD : Fintype.card D ≤ N) (hC : C (Emb.ofCompleted none τ) ≤ K)
    (hL : 0 ≤ L) (hP : L + U.D ≤ P * (1 + log k) ^ m) :
    slope p c (U.rate_nonneg D hL) n (Emb.ofCompleted none τ) + C (Emb.ofCompleted none τ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ chartCost p c N K P * (1 + log k) ^ m := by
  have hK := (C.nonneg _).trans hC
  have h₀ := chartCost_nonneg (p := p) (c := c) (N := N) hK (le_refl (0 : ℝ))
  have hm : 1 ≤ (1 + log k) ^ m :=
    one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hk))
  have hf := le_mul_of_one_le_right h₀ hm
  have hd : log (Fintype.card D) ≤ (N : ℝ) :=
    (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hD)
  rw [radial]
  unfold chartCost archRate at hf ⊢
  unfold Rule.rate
  linarith only [hd, hf, hP, hC, geo_unit_le hI]

/-- For a fixed expansion and digit rule, as in `Interpolation.arc`,
the same coefficient works at every level and for all the digit targets. -/
theorem arc_cost_fixed (c n m : ℕ) (hk : 1 ≤ k) (hI : Fintype.card I ≤ N)
    (hD : Fintype.card D ≤ N) (hC : C (Emb.ofCompleted none τ) ≤ K) (hL : 0 ≤ L) :
    slope p c (U.rate_nonneg D hL) n (Emb.ofCompleted none τ) + C (Emb.ofCompleted none τ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ chartCost p c N K (L + U.D) * (1 + log k) ^ m :=
  arc_cost U c n m hk hI hD hC hL
    (le_mul_of_one_le_right (add_nonneg hL U.nonneg)
      (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hk))))

/-- The common chart uses powers of independent roots, hence a zero
input slope. Use the same coefficient as for the arc. -/
theorem common_cost (m : ℕ) (hk : 1 ≤ k) (hI : Fintype.card I ≤ N)
    (hC : C (Emb.ofCompleted none τ) ≤ K) (hP : 0 ≤ P) :
    (Airy.arch 0 le_rfl : Airy qbar) (Emb.ofCompleted none τ) + C (Emb.ofCompleted none τ) +
      geo (fun _ : I => 1) (fun _ => 1) ≤ chartCost p c N K P * (1 + log k) ^ m := by
  have hK := (C.nonneg _).trans hC
  have hm : 1 ≤ (1 + log k) ^ m :=
    one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hk))
  refine le_trans ?_ (le_mul_of_one_le_right (chartCost_nonneg hK hP) hm)
  change 0 + C _ + _ ≤ _
  rw [zero_add]
  exact (add_le_add hC (geo_unit_le hI)).trans
    ((le_add_of_nonneg_right (show 0 ≤ archRate p c (N + 2) by unfold archRate; positivity)).trans
      (le_add_of_nonneg_right hP))

end SectionConjecture.LogBound.MovingGates.LocalPrice
