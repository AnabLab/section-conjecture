import SectionConjecture.LogBound.LeafLinks.Dyadic
import SectionConjecture.LogBound.BoundaryCosts.Paired
import SectionConjecture.LogBound.SeedEstimates.Scaled

/-!
# The physical register in units of the source signal

Trmean 53–88 and Proof-TemplateProducts §5. The invoice bounds the
logarithmic dimension of the page and the entire pile of modes before
the cast is chosen. On the original board the placement step is the
thermal scale. The three additional replica levels therefore cost a
factor of eight in the squared signal bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

open SeedEstimates LeafLinks PriceBounds BoundaryCosts.Physical

/-- A positive common coefficient for a given format and wire temperature. -/
def rateConstant (k t : ℝ) (D : ℕ) : ℝ :=
  1 + √(8 * (D : ℝ) * (t / k) ^ 2)

/-- The coefficient is positive even when the entire wire has width zero. -/
theorem rateConstant_pos (k t : ℝ) (D : ℕ) : 0 < rateConstant k t D := by
  unfold rateConstant
  positivity

/-- Normalize the dimension estimate at the paired replica by the
source signal. This comparison uses no data of the sampled gates. -/
theorem signal_rate_bound {k x : ℝ} (hk : 1 ≤ k) (m D : ℕ)
    (h : x ≤ D * (signal k (m + 3) / k) ^ 2) (t : ℝ) :
    x * t ^ 2 ≤ (signal k m * rateConstant k t D) ^ 2 := by
  calc
    _ ≤ D * (signal k (m + 3) / k) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = signal k m ^ 2 * (8 * D * (t / k) ^ 2) := by
      rw [div_pow, div_pow, signal_sq hk, signal_sq hk, pow_add]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hn : 0 ≤ 8 * (D : ℝ) * (t / k) ^ 2 := by positivity
      exact (Real.sq_sqrt hn).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)

local instance rateSky : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)

local notation "issued" => job v.moving.ℓ v.moving.gates v.moving.prep v.moving.q J v.moving.t

omit [Arena.Facts] in
/-- One bound on the format of the moving job works at every cast. -/
theorem moving_format :
    ∀ᶠ D : ℕ in atTop, ∀ n, ((issued) n).Form k n D := by
  filter_upwards [v.moving.budget.format v.moving.t] with D hD
  exact hD v.move.ready (capacity Stave.holds.choir a.c.large η)
    v.moving.ℓ v.moving.gates v.moving.q

variable (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {m n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal m b hb φ

include disk in
/-- The crew inequality for the job passes to the thermal rate on the
original moving register when the placement step equals epsilon. -/
theorem sample_rate (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D : ℕ} (hD : ∀ r, ((issued) r).Form k r D) :
    (mark).v.X.post.rate ≤ D * (signal k (m + 3) / k) ^ 2 := by
  have hw := sample_warm (Paired.sampling v he inner) cal m b hb φ disk
  rw [← hb]
  apply le_of_tendsto hw.hasRate
  change Crew a.c.pod.b.eps a.c.pod.b.U k (signal k b.n) D ((issued) b.n).X
  rw [← hs, a.c.step]
  exact (hD b.n).crew.narrow a.c.free

include disk in
/-- The squared rate hypothesis of `PriceChange.arch_error`, on the
specific moving register and normalized by the original replica. -/
theorem sample_rate_bound (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D : ℕ} (hD : ∀ r, ((issued) r).Form k r D) (t : ℝ) :
    (mark).v.X.post.rate * t ^ 2 ≤ (signal k m * rateConstant k t D) ^ 2 :=
  signal_rate_bound (one_le_two.trans a.c.large) m D
    (sample_rate v he inner cal hb φ disk hs hD) t

/-- The coefficient can be chosen before any calendar, replica,
private phase or disk. This is the choice of the rate field in the
moving operand design for the prescribed temperature. -/
theorem exists_rate_constant (hs : a.c.pod.b.step = a.c.pod.b.eps) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ} (cal : WindowCalendar w k e)
      {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
      (φ : Phases n) (disk : (v.seed he inner).Disk b),
      ((SamplingData.sample (Paired.sampling v he inner) cal m b hb φ).chart disk).X.post.rate *
        t ^ 2 ≤ (signal k m * C) ^ 2 := by
  obtain ⟨D, hD⟩ := (moving_format v).exists
  refine ⟨rateConstant k t D, rateConstant_pos .., ?_⟩
  intro m n cal b hb φ disk
  exact sample_rate_bound v he inner cal hb φ disk hs hD t

end
end SectionConjecture.LogBound.PriceChange
