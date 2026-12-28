import SectionConjecture.LogBound.TorusLevels.IssuePrices
import SectionConjecture.LogBound.MovingGates.ChartCost
import SectionConjecture.LogBound.PriceChange.IssuedRoles
import SectionConjecture.LogBound.PriceRows.ProgramCalendars

/-!
# One tariff for the two substituted charts

Trperiod 815–848 and trchoice 6–9, 46–60. Fix the chart, the
coefficient bounds, the actual time charge and the two linear depth
floors. The same limits apply to the mode of every request, on every
accepted lift. The cost bounds use no identification of the two
markings and no bound on the number of labels.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy)
open MovingGates LocalPrice Radial Ground PriceChange.RoleSlots

namespace WireLimits

variable {p : Nat.Primes} {F : Type} [Field F] {φ : F →+* qbar}
    {v : Emb qbar} {b : ℕ} (U : Rule φ v p b)
    (B : Scales.Band) (c N n₀ C₀ : ℕ)
    {L K D M time delta err : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (htime : 0 < time) (hdelta : 0 < delta) (herr : 0 < err)

/-- The expansion contributes L and the digit rule contributes U.D.
The common side uses the very same coefficient. -/
def forCharts : WireLimits where
  D := D
  H := chartCost p c N K (L + U.D)
  u := min 1 (min time (min delta err))
  t := min (7 / 10) B.lower
  C := M
  m := 1
  n₀ := n₀
  C₀ := C₀
  height := by decide
  route := hD
  cost := chartCost_nonneg hK (add_nonneg hL U.nonneg)
  lower := lt_min zero_lt_one (lt_min htime (lt_min hdelta herr))
  sampling := lt_min (by norm_num) (by
    unfold Scales.Band.lower Scales.Band.upper
    have := B.gamma.1
    positivity)
  upper := hM

local notation "r" => forCharts U B c N n₀ C₀ hL hK hD hM htime hdelta herr

/-- At the chosen truncation, specialize to the two actual inverse
charts. The embedding can be different at each lift. -/
theorem both_costs {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {A A' : Airy qbar} (σ : qbar →+* ℂ) {k : ℝ} (hk : 1 ≤ k)
    (hI : Fintype.card (X ⊕ Y) ≤ N) (hZ : Fintype.card Z ≤ N)
    (ha : A (Emb.ofCompleted none σ) ≤ K) (hb : A' (Emb.ofCompleted none σ) ≤ K) :
    let o := Emb.ofCompleted none σ
    let n := ⌊k ^ 2⌋₊
    (n : ℝ) ≤ k ^ 2 ∧
    slope p c (U.rate_nonneg Z hL) n o + A o + geo (fun _ : X ⊕ Y => 1) (fun _ => 1) ≤
      (r).H * (1 + log k) ^ (r).m ∧
    (Airy.arch 0 le_rfl : Airy qbar) o + A' o + geo (fun _ : Y => 1) (fun _ => 1) ≤
      (r).H * (1 + log k) ^ (r).m := by
  intro o n
  have hY := (Fintype.card_le_of_injective (Sum.inr : Y → X ⊕ Y)
    Sum.inr_injective).trans hI
  exact ⟨Nat.floor_le (sq_nonneg _),
    arc_cost_fixed (τ := σ) U c n 1 hk hI hZ ha hL,
    common_cost (p := p) (c := c) (τ := σ) 1 hk hY hb (add_nonneg hL U.nonneg)⟩

/-- The wire lower bounds for both roles at the original mode, with
the linear cusp coefficient used in the retained grid comparison. -/
theorem both_depths {depth j : ℕ} (x : B.ProgramMode depth) (D₀ : Depths)
    (ha : D₀.a = (x.val.val.1 : ℝ)) (ht : D₀.time.val = time)
    (hd : delta ≤ D₀.delta.val) (he : err ≤ D₀.error.val)
    {k : ℝ} (hk : 0 < k)
    (cusp : ∃ z ∈ Set.Icc (2 * ((j + 3 : ℕ) : ℝ)) M, D₀.Sm.val = z * k) :
    (r).t ≤ x.exponent ∧ (r).t ≤ D₀.a ∧ (r).t ≤ 1 ∧ (r).u ≤ 1 ∧
      (r).u ≤ D₀.delta.val ∧ (r).u ≤ D₀.error.val ∧ (r).u ≤ D₀.time.val ∧
      (r).u * k ≤ D₀.Sm.val ∧ ∃ z ∈ Set.Icc (r).u (r).C, D₀.Sm.val = z * k := by
  obtain ⟨z, ⟨lo, hi⟩, eq⟩ := cusp
  have hu : (r).u ≤ 1 := min_le_left _ _
  have hz := hu.trans ((show (1 : ℝ) ≤ 2 * ((j + 3 : ℕ) : ℝ) by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]).trans lo)
  have hs : (r).u ≤ min time (min delta err) := min_le_right _ _
  have hr := hs.trans (min_le_right _ _)
  rw [ha, ht]
  exact ⟨(min_le_left _ _).trans (B.admitted_common x.admitted).floor.le,
    (min_le_right _ _).trans x.admitted.1.1, (min_le_left _ _).trans (by norm_num : (7:ℝ)/10 ≤ 1),
    hu, hr.trans (min_le_left _ _ |>.trans hd), hr.trans (min_le_right _ _ |>.trans he),
    hs.trans (min_le_left _ _), (mul_le_mul_of_nonneg_right hz hk.le).trans_eq eq.symm,
    z, ⟨hz, hi⟩, eq⟩

end WireLimits
end SectionConjecture.LogBound.SeedEstimates
