import SectionConjecture.LogBound.PriceChange.JointRate

/-!
# Rate of the active pages with fresh transport modes

Trcal 449–478 and trmean 53–88. The extra modes may vary with the
Taylor degree, keeping the placement depth fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

open SeedEstimates LeafLinks PriceBounds BoundaryCosts.Physical

local instance transportSky : InterpolationSystem := recovery.sky

/-- Adding the fresh modes for the last scalar gate leaves the
coefficient for the two pages unchanged. -/
theorem interpose_rate {ι : Type} {s : ThermalScale ι} {X Y M : ThermalReg s}
    (hx : X.Warm) (hy : Y.Warm) (hm : M.HasRate 0) :
    (X ◇ M ◇ Y).rate = (X ◇ Y).rate := by
  rw [(hx.hasRate.pair (hm.pair hy.hasRate)).rate, zero_add, (hx.hasRate.pair hy.hasRate).rate]

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)

local notation "movingJob" => job v.moving.ℓ v.moving.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

variable (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {m n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal m b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk

/-- Slot and rate bounds for the same active pair with the transport
register used by the scalar end gate. The format of each preparation
is still the one chosen before the replica. -/
theorem transport_register (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D E : ℕ} (hD : ∀ r, ((movingJob) r).Form k r D)
    (hE : ∀ r, ((scalarJob) r).Form k r E) (t : ℝ) (q : ℕ) :
    let c := chart₀
    ∀ M : Safe c.F.C.mood, c.c.l.Radius.ok M → M.post.Warm → M.post.HasRate 0 →
      let X := c.X ◇ M ◇ c.Y
      X.post.Warm ∧ X.post.rate * t ^ 2 ≤ (signal k m * rateConstant k t (D + E)) ^ 2 ∧
        ∀ t₀ : c.s.Tray, ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR X q ◇ t₀.reg ∧
          t.reg.post = ampR X.post q ◇ t₀.reg.post := by
  intro c M ho hw hr X
  have hx := sample_warm (Paired.sampling v he inner) cal m b hb φ disk
  have hy := sample_scalar_warm v he inner cal hb φ
  refine ⟨hx.pair (hw.pair hy), ?_, exists_active_tray c (A := X) ?_ q⟩
  · change (c.X.post ◇ M.post ◇ c.Y.post).rate * t ^ 2 ≤ _
    rw [interpose_rate (X := c.X.post) (Y := c.Y.post) hx hy hr]
    exact sample_pair_rate_bound v he inner cal hb φ disk hs hD hE t
  · exact c.c.l.Radius.pair (sample_radius (Paired.sampling v he inner) cal m b hb φ disk)
      (c.c.l.Radius.pair ho (table_ok (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W)
        v.scalar.prep.pile))

end
end SectionConjecture.LogBound.PriceChange
