import SectionConjecture.LogBound.PriceChange.Rate
import SectionConjecture.LogBound.LeafLinks.PhysicalTray

/-!
# Placement of the joint active register

Trcal 153–189, trwindow 209–221 and Proof-TemplateProducts §5. Both
issued pages and their mode registers participate in the template
comparison. Their logarithmic dimensions add in the same signal units.
The moving tray admits the full amplifier of this pair as a prefix.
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

local instance jointRateSky : InterpolationSystem := recovery.sky

/-- The format allowances add when two warm registers are placed together. -/
theorem pair_rate_le {ι : Type} {s : ThermalScale ι} {X Y : ThermalReg s}
    (hx : X.Warm) (hy : Y.Warm) {D E : ℕ} {r : ℝ}
    (hX : X.rate ≤ D * r) (hY : Y.rate ≤ E * r) :
    (X ◇ Y).rate ≤ (D + E : ℕ) * r := by
  rw [(hx.hasRate.pair hy.hasRate).rate, Nat.cast_add, add_mul]
  exact add_le_add hX hY

/-- Any active register in the catalogue can be repeated in fresh slots
before the old moving tray, preserving its original order. -/
theorem exists_active_tray {k : ℝ} {w : Regime} {P d : ℕ} (c : ProductDisks.Chart w k P d)
    {A : Safe c.F.C.mood} (ha : c.c.l.Radius.ok A) (q : ℕ) (t₀ : c.s.Tray) :
    ∃ t : c.s.Tray, t₀ ≤ t ∧ t.reg = ampR A q ◇ t₀.reg ∧
      t.reg.post = ampR A.post q ◇ t₀.reg.post := by
  have hq : c.c.l.Radius.ok (ampR A q) := by
    induction q with
    | zero => exact ha
    | succ _ ih => exact c.c.l.Radius.pair ih ih
  obtain ⟨u, hu, he⟩ := c.c.l.fresh t₀ hq
  refine ⟨u.pair t₀ hu.symm, Supply.Tray.right_le_pair hu.symm, ?_, ?_⟩
  · change u.reg ◇ t₀.reg = _
    rw [he]
  · change u.reg.post ◇ t₀.reg.post = _
    rw [he, post_ampR]

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)

omit [Arena.Facts] in
/-- Convert the crew bound to the rate of the physical table before
installing either preparation on the common board. -/
theorem table_rate {η₀ : ℝ} (p : Program k η₀ J ε)
    (hs : a.c.pod.b.step = a.c.pod.b.eps) {D n : ℕ}
    (hf : (job p.ℓ p.gates p.prep p.q J p.t n).Form k n D) :
    ((fest I (melodies k η₀)).table n (p.Y × p.prep.W) p.prep.pile).post.rate ≤
      D * (signal k n / k) ^ 2 := by
  have hw := table_warm (c := a.c) I η₀ n (p.Y × p.prep.W) p.prep.pile
  apply le_of_tendsto hw.hasRate
  change Crew a.c.pod.b.eps a.c.pod.b.U k (signal k n) D (job p.ℓ p.gates p.prep p.q J p.t n).X
  rw [← hs, a.c.step]
  exact hf.crew.narrow a.c.free

local notation "movingJob" => job v.moving.ℓ v.moving.gates v.moving.prep v.moving.q J v.moving.t
local notation "scalarJob" => job v.scalar.ℓ v.scalar.gates v.scalar.prep v.scalar.q J v.scalar.t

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

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal m b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk

/-- The scalar table uses the same replica and thermal scale as the moving table. -/
theorem sample_scalar_warm : (mark).v.Y.post.Warm :=
  table_warm (c := a.c) I v.η' b.n (v.scalar.Y × v.scalar.prep.W) v.scalar.prep.pile

/-- Both active factors have dyadic dimensions and finite rate. -/
theorem sample_pair_warm : ((chart₀).X.post ◇ (chart₀).Y.post).Warm :=
  (sample_warm (Paired.sampling v he inner) cal m b hb φ disk).pair
    (sample_scalar_warm v he inner cal hb φ)

/-- The full pair of pages and piles belongs to the moving slot catalogue. -/
theorem sample_pair_radius : (chart₀).c.l.Radius.ok ((chart₀).X ◇ (chart₀).Y) :=
  (chart₀).c.l.Radius.pair (sample_radius (Paired.sampling v he inner) cal m b hb φ disk)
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
  pair_rate_le (sample_warm (Paired.sampling v he inner) cal m b hb φ disk)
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
      let c := (SamplingData.sample (Paired.sampling v he inner) cal m b hb φ).chart disk
      (c.X.post ◇ c.Y.post).rate * t ^ 2 ≤ (signal k m * C) ^ 2 := by
  obtain ⟨D, hd⟩ := (moving_format v).exists
  obtain ⟨E, he'⟩ := (scalar_format v).exists
  refine ⟨rateConstant k t (D + E), rateConstant_pos .., ?_⟩
  intro m n cal b hb φ disk
  exact sample_pair_rate_bound v he inner cal hb φ disk hs hd he' t

end
end SectionConjecture.LogBound.PriceChange
