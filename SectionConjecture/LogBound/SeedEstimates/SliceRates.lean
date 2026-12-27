import SectionConjecture.LogBound.BoundaryCosts.PairedSlices
import SectionConjecture.LogBound.PriceChange.TransportRate
import SectionConjecture.LogBound.ScalarSteps.TaylorSlot

/-!
# Rate and placement of the complex slice with its scalar partner

Trcal 153–189, 449–478 and trwindow 209–221. Both preparations
have their own format allowance at the same replica. Keep a single
coefficient, independent of the phase, calendar, Taylor degree and
initial tray.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

open PriceChange (signal_rate_bound pair_rate_le rateConstant rateConstant_pos table_rate
  exists_active_tray interpose_rate)
open LeafLinks PriceBounds BoundaryCosts.Physical

local instance : InterpolationSystem := recovery.sky

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {B₀ : Type} [Fintype B₀] {ι : B₀ → Type} [∀ j, Finite (ι j)]
    {H : ℝ} {M₀ : ℕ} (v : ArchSlice.Paired a ι I w η J ε e H M₀)

local notation "movingJob" => job v.moving.ℓ v.move.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

omit [Arena.Facts] in
/-- One bound on the format of the moving job works at every cast. -/
theorem moving_format :
    ∀ᶠ D : ℕ in atTop, ∀ n, ((movingJob) n).Form k n D := by
  filter_upwards [v.moving.budget.format v.moving.t] with D hD
  exact hD v.move.ready (capacity Stave.holds.choir a.c.large η)
    v.moving.ℓ v.move.gates v.moving.q

omit [Arena.Facts] in
/-- The scalar invoice bounds every replica with its own mode parameter. -/
theorem scalar_format :
    ∀ᶠ E : ℕ in atTop, ∀ n, ((scalarJob) n).Form k n E := by
  filter_upwards [v.scalar.budget.format v.scalar.t] with E hE
  exact hE v.fixed.ready (capacity Stave.holds.choir a.c.large v.η')
    v.scalar.ℓ v.scalar.gates v.scalar.q

variable (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {m n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)

local notation "info" => ArchSlice.Paired.sampling v he inner
local notation "mark" => SamplingData.sample (info) cal m b hb φ

include disk in
/-- The crew inequality for the job passes to the thermal rate on the
original moving register when the placement step equals epsilon. -/
theorem sample_rate (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D : ℕ} (hD : ∀ r, ((movingJob) r).Form k r D) :
    (mark).v.X.post.rate ≤ D * (signal k (m + 3) / k) ^ 2 := by
  have hw := sample_warm (info) cal m b hb φ disk
  rw [← hb]
  apply le_of_tendsto hw.hasRate
  change Crew a.c.pod.b.eps a.c.pod.b.U k (signal k b.n) D ((movingJob) b.n).X
  rw [← hs, a.c.step]
  exact (hD b.n).crew.narrow a.c.free

include disk in
/-- The squared rate hypothesis of `PriceChange.arch_error`, on the
specific moving register and normalized by the original replica. -/
theorem sample_rate_bound (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D : ℕ} (hD : ∀ r, ((movingJob) r).Form k r D) (t : ℝ) :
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
      ((SamplingData.sample (info) cal m b hb φ).chart disk).X.post.rate *
        t ^ 2 ≤ (signal k m * C) ^ 2 := by
  obtain ⟨D, hD⟩ := (moving_format v).exists
  refine ⟨rateConstant k t D, rateConstant_pos .., ?_⟩
  intro m n cal b hb φ disk
  exact sample_rate_bound v he inner cal hb φ disk hs hD t

local notation "chart₀" => Seeds.Realized.chart (mark) disk

/-- The scalar table uses the same replica and thermal scale as the moving table. -/
theorem sample_scalar_warm : (mark).v.Y.post.Warm :=
  table_warm (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile

/-- Both active factors have dyadic dimensions and finite rate. -/
theorem sample_pair_warm : ((chart₀).X.post ◇ (chart₀).Y.post).Warm :=
  (sample_warm (info) cal m b hb φ disk).pair
    (sample_scalar_warm v he inner cal hb φ)

/-- The full pair of pages and piles belongs to the moving slot catalogue. -/
theorem sample_pair_radius : (chart₀).c.l.Radius.ok ((chart₀).X ◇ (chart₀).Y) :=
  (chart₀).c.l.Radius.pair (sample_radius (info) cal m b hb φ disk)
    (table_ok (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile)

/-- Choose all placement slots for the active pair above any initial tray. -/
theorem exists_pair_tray (q : ℕ) :
    let c := chart₀
    ∀ t₀ : c.s.Tray, ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR (c.X ◇ c.Y) q ◇ t₀.reg ∧
      t.reg.post = ampR (c.X.post ◇ c.Y.post) q ◇ t₀.reg.post :=
  exists_active_tray (chart₀) (sample_pair_radius v he inner cal hb φ disk) q

/-- Apply the scalar crew bound to the actual second register. -/
theorem sample_scalar_rate (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {E : ℕ} (hE : ∀ r, ((scalarJob) r).Form k r E) :
    (mark).v.Y.post.rate ≤ E * (signal k (m + 3) / k) ^ 2 := by
  rw [← hb]
  exact table_rate (a := a) (I := I) v.scalar hs (hE b.n)

/-- Add the two independent format bounds at the paired replica. -/
theorem sample_pair_rate (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D E : ℕ} (hD : ∀ r, ((movingJob) r).Form k r D)
    (hE : ∀ r, ((scalarJob) r).Form k r E) :
    ((chart₀).X.post ◇ (chart₀).Y.post).rate ≤
      (D + E : ℕ) * (signal k (m + 3) / k) ^ 2 :=
  pair_rate_le (sample_warm (info) cal m b hb φ disk)
    (sample_scalar_warm v he inner cal hb φ)
    (sample_rate v he inner cal hb φ disk hs hD)
    (sample_scalar_rate v he inner cal hb φ hs hE)

/-- The normalized placement bound for the joint active register. -/
theorem sample_pair_rate_bound (hs : a.c.pod.b.step = a.c.pod.b.eps)
    {D E : ℕ} (hD : ∀ r, ((movingJob) r).Form k r D)
    (hE : ∀ r, ((scalarJob) r).Form k r E) (t : ℝ) :
    ((chart₀).X.post ◇ (chart₀).Y.post).rate * t ^ 2 ≤
      (signal k m * rateConstant k t (D + E)) ^ 2 :=
  signal_rate_bound (one_le_two.trans a.c.large) m (D + E)
    (sample_pair_rate v he inner cal hb φ disk hs hD hE) t

/-- Choose the common coefficient using the two invoice bounds before
choosing a calendar, replica, phase or disk. -/
theorem exists_pair_rate_constant (hs : a.c.pod.b.step = a.c.pod.b.eps) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ} (cal : WindowCalendar w k e)
      {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
      (φ : Phases n) (disk : (v.seed he inner).Disk b),
      let c := (SamplingData.sample (info) cal m b hb φ).chart disk
      (c.X.post ◇ c.Y.post).rate * t ^ 2 ≤ (signal k m * C) ^ 2 := by
  obtain ⟨D, hd⟩ := (moving_format v).exists
  obtain ⟨E, he'⟩ := (scalar_format v).exists
  refine ⟨rateConstant k t (D + E), rateConstant_pos .., ?_⟩
  intro m n cal b hb φ disk
  exact sample_pair_rate_bound v he inner cal hb φ disk hs hd he' t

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
  have hx := sample_warm (info) cal m b hb φ disk
  have hy := sample_scalar_warm v he inner cal hb φ
  refine ⟨hx.pair (hw.pair hy), ?_, exists_active_tray c (A := X) ?_ q⟩
  · change (c.X.post ◇ M.post ◇ c.Y.post).rate * t ^ 2 ≤ _
    rw [interpose_rate (X := c.X.post) (Y := c.Y.post) hx hy hr]
    exact sample_pair_rate_bound v he inner cal hb φ disk hs hD hE t
  · exact c.c.l.Radius.pair (sample_radius (info) cal m b hb φ disk)
      (c.c.l.Radius.pair ho (table_ok (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W)
        v.scalar.prep.pile))

open ScalarSteps

/-- One rate coefficient and the full tray for every shared Taylor calendar.
The mode is fixed by the actual order of the paired replica before the
placement slots are chosen. -/
theorem exists_calendar_register (hs : a.c.pod.b.step = a.c.pod.b.eps) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m n : ℕ} (cal : WindowCalendar w k e)
      {b : (fest I (melodies k η)).Cast} (hb : b.n = m + 3)
      (φ : Phases n) (disk : (v.seed he inner).Disk b) {N : ℕ} (orders : SharedOrders k N)
      (q : ℕ),
      letI : ∀ i, NeZero (Calendar.width orders m i) :=
        fun _ => ⟨(Calendar.positive orders).ne'⟩
      let c := (SamplingData.sample (info) cal m b hb φ).chart disk
      let M := safeMode a.c.pod (Calendar.width orders m)
      let X := c.X ◇ M ◇ c.Y
      M.post.Warm ∧ X.post.Warm ∧ X.post.rate * t ^ 2 ≤ (signal k m * C) ^ 2 ∧
        ∀ t₀ : c.s.Tray, ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR X q ◇ t₀.reg ∧
          t.reg.post = ampR X.post q ◇ t₀.reg.post := by
  obtain ⟨D, hd⟩ := (moving_format v).exists
  obtain ⟨E, he'⟩ := (scalar_format v).exists
  refine ⟨rateConstant k t (D + E), rateConstant_pos .., ?_⟩
  intro m n cal b hb φ disk N orders q
  let : ∀ i, NeZero (Calendar.width orders m i) :=
    fun _ => ⟨(Calendar.positive orders).ne'⟩
  have ht := Calendar.tuned (w := a.c.pod.W.thermalScale) orders a.c.large one_pos m id
    (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick))
  have hr := mode_hasRate ht (.of_forall (congrFun (a.c.tick.trans (a.c.step.symm.trans hs))))
  have hw := hr.warm (Calendar.dyadic orders m id)
  exact ⟨hw, transport_register v he inner cal hb φ disk hs hd he' t q
    (safeMode a.c.pod (Calendar.width orders m)) (mode_ok a.c ht) hw hr⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Paired
