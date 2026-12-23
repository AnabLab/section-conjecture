import SectionConjecture.LogBound.Matched.Measurable
import OAI.NumberTheory.Transcendence.VolumeComparison.ScoreVariables.Archimedean
import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Interpolation
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SeriesInterpolationProofs

/-!
# Auxiliary score coordinates in the matched comparison

Section 23.4 and [S], Proposition `prop:comparison-volume`. Attach
the score coordinates to the given list of generic phases without
changing the original arguments.
-/

namespace SectionConjecture.LogBound.Matched

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Filter Topology MeasureTheory

open VolumeComparison.ScoreVariables PeriodBounds.ExactCosts Arith
open scoped EmbeddingLaw
attribute [local instance] primes_fact

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
  [Fintype Q] [Fintype C] [Nonempty C] [Fintype J] [NumberField K]
  {T : Test M Y Q C J K}
  {d : Level} {N A : ℝ} {e : J → ℕ+} {S : J → ℝ} {s : GrowthBudget K e}
  {W : J → ℝ} (i : K →+* F) (hr : T.TestBound d N S s)

/-- The coefficient interpolation estimate for generic phases.
The only input beyond [S]'s interpolation code is the preceding
attainment and measurability theorem. -/
theorem frost : TensorSeries.Frost :=
  @TensorSeries.Frost.of_prerequisites Listen.holds watch

include hr in
omit [Fintype Q] [Nonempty C] in
/-- A precision of half a temperature unit in the auxiliary
scores is enough for the relative depth bound in [S]. -/
theorem rounded (ha : 0 < A) (hw : Rounded S A d.k W)
    {y : Option C → ℝ} (hy : Curl T d N A (d.lam / 2) y) :
    Rounded (span T d N S) A d.k (Sum.elim W y) := by
  rintro (j|c)
  · exact hw j
  change |y c - slack T d N c / A| ≤ 1 / (2 * d.k) * (slack T d N c / A)
  rw [abs_of_nonneg (sub_nonneg.mpr (hy.low c))]
  have hk := d.k_pos
  have hl := d.lam_pos
  refine (le_div_iff₀' (mul_pos ha hl)).mpr (hy.up c) |>.trans ?_
  field_simp
  exact long_slack hr c

variable [HasFullValueGroup] {p : Nat.Primes}
  (g : Fountain p.val) {slot : Pins J C → ℕ} (wind : J → ℕ+)
  {x : J → ℂ_[p.val]}

omit [Fintype C] [Nonempty C] [Fintype J] [HasFullValueGroup] in
/-- Add score variables of winding one to the prescribed tuple.
Their values and the root coordinates meet the mesh conditions
simultaneously. -/
theorem extended {y : Option C → ℝ} {z : Option C → ℂ_[p.val]}
    (hz : Edge y z) (hx : ∀ j, ‖x j‖ = rad e W j) :
    ∀ j, ‖Sum.elim x z j‖ = rad (teeth e) (Sum.elim W y) j := by
  rintro (j|c)
  · exact hx j
  simp [rad, teeth, hz c]

omit [Fintype C] [Nonempty C] [Fintype J] in
/-- A unit on a score variable preserves its prescribed radius. -/
theorem edge {y : Option C → ℝ} {z : Option C → ℂ_[p.val]}
    (hz : Edge y z) :
    Edge y (g.swirl slot (Sum.elim wind 1) (Sum.elim x z) ∘ Sum.inr) := by
  intro c
  exact (TensorSeries.swirl_norm (p := p) _ _ _ _ _).trans (hz c)


variable [CharZero F] [Algebra.IsAlgebraic ℚ F] {V : Set RPlace} {r : Roof F V}

/-- The hub fee at a generic point, before passing to the volume. -/
def chilled {t : ℝ} (T : Test M Y Q C J K) (i : K →+* F) (g : Fountain p.val)
    (slot : J → ℕ) (wind : J → ℕ+) (x : J → ℂ_[p.val]) (w : C → ℂ) (h : ℝ)
    (z : Slip F p t) : ℝ :=
  T.fee (.frozen .full g.deluge.lift (z.1.comp i) (g.swirl slot wind x)) w
    (g.deluge.lift.up z.2) h

/-- Use the two sides of the interpolation estimate at a single
hub height. Only the original variables survive in the row fee.
The same slot map works for all heights and all prices. -/
theorem compare [Nonempty Q] (ha : 1 ≤ A) (hs : Function.Injective slot)
    (hw : Rounded S A d.k W) (hx : ∀ j, ‖x j‖ = rad e W j)
    {w : C → ℂ} (hc : T.Scored (.frost .full) (A * d.lam) (A * (d.R / d.k)) w)
    {h c : ℝ} {z : Slip F p (A * d.lam)} (hg : s.Good S A p (z.1.comp i))
    (hp : (gust i hr).Receipt r.bench A h z c) :
    |chilled T i g (slot ∘ Sum.inl) wind x w h z - T.target r.bench i e d.lam S| ≤
      A * (d.R / d.k) + d.lam / 2 + (c + 3 * (gust i hr).bit A) := by
  let _ : TensorSeries.Frost := frost
  have ha' := zero_lt_one.trans_le ha
  obtain ⟨y, hy, u, hu⟩ := curl_cp (T := T) (N := N) (d := d) (p := p.val) ha'
    (half_pos d.lam_pos)
  let v := g.swirl slot (Sum.elim wind 1) (Sum.elim x u)
  have hv : Edge y (v ∘ Sum.inr) := edge g wind hu
  let o := TensorSeries.rink (p := p) g
  have hn := ScoreVariables.lit (T := T) i (o.port z.1 v) (y := y) hv
  have h₁ := TensorSeries.focusHead (r := r) hp ha rfl (favorable hr hg) g
    (rounded hr ha' hw hy) hs (wind := Sum.elim wind 1) (x := Sum.elim x u)
    (extended (p := p) hu hx) hn
  rw [ScoreVariables.target i hr] at h₁
  have h₂ := fee_gap i hr o z.1 z.2 (h := h) ha' rfl hc hy (x := v) hv
  exact (abs_sub_le _ _ _).trans (add_le_add h₂ h₁)


omit [HasFullValueGroup] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
/-- Charge the two score tolerances, the integrated coefficient
bound and the radial perturbation to the [S] rate. -/
theorem rate [Nonempty Q] (ha : 1 ≤ A) :
    A * (d.R / d.k) + d.lam / 2 + (21 * (gust i hr).spend A + 3 * (gust i hr).bit A)
      ≤ s.rate d N S A * d.R := by
  have ha' := zero_lt_one.trans_le ha
  have h₁ : A * (d.R / d.k) ≤ (gust i hr).bit A := by
    rw [TensorSeries.bit, ← mul_div_assoc, mul_comm A, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right cash_high (div_nonneg ha'.le d.k_pos.le)
  have h₂ : d.lam / 2 ≤ (gust i hr).bit A :=
    (show d.lam / 2 ≤ d.R / d.k by linarith [d.lam_le]).trans (liquid i hr ha)
  refine le_trans ?_ (funded_rate i hr ha')
  have hs := mul_le_mul_of_nonneg_right (one_le_swellFactor N) ((gust i hr).spend_pos ha').le
  linarith only [h₁, h₂, hs, (gust i hr).bit_le ha', (gust i hr).spend_pos ha']


end
end SectionConjecture.LogBound.Matched
