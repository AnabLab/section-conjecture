import SectionConjecture.LogBound.PriceChange.OrdinarySchedule
import SectionConjecture.LogBound.PriceChange.PreparedPanel
import SectionConjecture.LogBound.PriceChange.MenuEntry
import SectionConjecture.LogBound.PriceChange.TerminalModes

/-!
# Install one reserved reading with its terminal schedule

Trchoice 348–425 and trsync 102–115. The ordered slot uses the
menus of its original bill pair. The terminal tags are supplied in
register order. Their number is fixed by the common scalar shape.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

open SeedEstimates SeedEstimates.TourFormats.ScalarBills
open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs
open PadicSchanuel TorusCovariance
attribute [local instance] TorusCovariance.Run.fin

variable {h d : ℕ} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}
  {F : TourFormats} {band : Scales.Band} {δ B L₀ : ℝ}
  {hδ : 0 < δ} {hB : 0 ≤ B} {sf : ScalarFormats}
  {res : F.Reservation h d band hδ hB L₀} {bills : TourFormats.ScalarBills res sf}
  {depth time : ℕ} {T₀ : ℝ} (menus : bills.Menus depth time T₀)
  (pick : Request h d → Choices F sf)

variable {Bm : Model} {q N i : ℕ} {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {η G : ℝ} {M : F.Z → ℕ} {entry₀ : ∀ ν j, Γ i → Fin (n ν j) → F.Z}

open SeedEstimates.ArchSlice BoundaryCosts.Physical MeasuredFlags

open Schanuel Presentation Circuit CAT Window
open LeafPlacement LeafTemplates ScalarSteps PriceChange
open Grid (ScaleCap)
open Arith PeriodBounds.ExactCosts


variable (V : MarkedArray a F.ι res.regime η res.J
    (Book.accuracy (PassiveWindows.allowance (δ / 100) B / 4 / 2) (5 * Request.count h d)) e G M entry₀)
  (ha : 0 < Book.accuracy (PassiveWindows.allowance (δ / 100) B / 4 / 2) (5 * Request.count h d))
  (inner : ∀ β ≤ res.regime.βmax, ∀ z : ℂ,
    ‖z‖ ≤ Real.exp (-res.regime.C * (((k i) ^ 2 : ℕ) : ℝ)) → z ∈ specDom ((((k i) ^ 2 : ℕ) : ℝ) ^ β))
  [Nonempty (Γ i)]
  {m : ℕ} {Y : Type}
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a (V.issue ha inner) e X (PassiveWindows.allowance (δ / 100) B))
  (s : Positions (w := res.regime) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (a := a) (u := u) (k := k) (Γ := Γ) (i := i) (σ := δ / 100) (B := B)
    (n := n) (w := res.regime) (p₀ := V.issue ha inner) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
  (hp : Prepared (u := u) (a := a) (Γ := Γ) (k := k) (i := i) (σ := δ / 100) (B := B)
    (p₀ := V.issue ha inner) R s b)
  (c : Request h d × Test)

variable {R₀ : Roof qbar Set.univ} (companion : ThermalSamples.Companion R₀ a)
    (j₀ : ℕ) {L : ℕ} (orders : SharedOrders (((k i) ^ 2 : ℕ) : ℝ) L)
    (shape : Polylogarithm.Shape)
    {Tag : Type}
    (raw : ∀ j, Tag → (Safe.post (transportModes a.c orders m 0) ◇ ((groups R s b φ c).v j).Y.post ⇝
      Safe.post (transportModes a.c orders m 0) ◇ ((groups R s b φ c).v j).Y.post))
    (tags : Fin (Fintype.card shape.Q + 1) → Tag)
    (receipts : ∀ j, let q := V.pairAt c j
      let z := (menus.entry c.1 (pick c.1) c.2).index
      q.moving.budget.invoice.recipe = (res.bill z.1).invoice.recipe ∧
      q.moving.budget.invoice.budget ≤ (res.bill z.1).invoice.budget ∧
      q.scalar.budget.invoice.recipe = (bills.bill z.2).invoice.recipe ∧
      q.scalar.budget.invoice.budget ≤ (bills.bill z.2).invoice.budget)
    (probes : ∀ j, (V.pairAt c j).moving.t ≤ 0 ∧ (V.pairAt c j).scalar.t ≤ 0)
    {W : Fin (count (Γ i) n c) → Type} [∀ j, PeriodBounds.Alphabet (W j)]
    [∀ j, AddCommGroup (W j)] {x y : ∀ j, a.c.fuel.A (W j)}
    (link : ∀ j, Link (((V.pairAt c) j).seed ha inner) (x j) (PassiveWindows.allowance (δ / 100) B))
    (chart : ∀ j, FlagMetric.RayCharts (W j))
    (level : ∀ j, (chart j).depth = PairPlan.rayDepth depth c.2)
    (ray : ∀ j, (chart j).ray a.c.fuel.A ScaleCap.l (time * ScaleCap.width) = y j)
    (expr : ∀ j, let r := entry (Γ i) n c j
      (R.test c.1 c.2 r.1 r.2).expr =
        .perm (link j).e.toEquiv ((chart j).expr res.J (time * ScaleCap.width)))

set_option quotPrecheck false in
local notation "chosen" => menus.entry c.1 (pick c.1) c.2
set_option quotPrecheck false in
local notation "idx" => (menus.entry c.1 (pick c.1) c.2).index
set_option quotPrecheck false in
local notation "page" j:max => ((groups R s b φ c).v j).Y.post

set_option quotPrecheck false in
local notation "paid" => menus.paid V inner c idx receipts probes
set_option quotPrecheck false in
local notation "gates" => fun j => TerminalBudget.Schedule.gate a.c orders m (page j) (raw j) tags

set_option maxHeartbeats 400000 in
/-- Install the plan of the reserved reading order at the selected
cast. The physical gate and mode count come from the same schedule. -/
def scheduledPanel :
    MarkedArray.Installation V c m v.stage.B.d (s.L c.1 (alt c.1))
      (X c.1 c.2) (δ / 100 / 4) (PassiveWindows.allowance (δ / 100) B) :=
  preparedPanel V ha inner R s b φ hp c (paid).1 companion j₀ orders (Fintype.card shape.Q)
    (gates) (bills.input idx) (paid).2.1 (paid).2.2.1 (paid).2.2.2.1 (paid).2.2.2.2
    link chart level ray expr (chosen).plan (chosen).pick (chosen).cost

set_option quotPrecheck false in
local notation "panel" => scheduledPanel menus pick V ha inner R s b φ hp c companion j₀
  orders shape raw tags receipts probes link chart level ray expr

set_option maxHeartbeats 400000 in
/-- The registered design, ordering, scalar phase and terminal gates
are those of this reading, simultaneously at every mark. -/
theorem scheduledPanel_spec :
    (panel).design = (menus.templates (c.1, pick c.1)).reading c.2 ∧
    (panel).group = groups R s b φ c ∧ (panel).order = s.order c ∧
    (panel).z = angle v.stage.setup sel u j₀ ∧ (panel).extra = Fintype.card shape.Q ∧
    (∀ j, (panel).gate j = TerminalBudget.Schedule.gate a.c orders m (page j) (raw j) tags) :=
  ⟨(panel).design_eq.trans (chosen).design, rfl, rfl, rfl, rfl, fun _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- The terminal walk starts at the installed split point and ends
at the original scalar target of the same marked occurrence. -/
theorem scheduledPanel_endpoints (j : Fin (count (Γ i) n c)) :
    let r := entry (Γ i) n c j
    let seed := (V.pairAt c j).seed ha inner
    ((panel).A j).z = (fest a.c.fuel.ink seed.M').target seed.d' seed.J' b.cast seed.y' ∧
      ((panel).A j).y = (fest a.c.fuel.ink seed.M').target seed.d' seed.J b.cast
        (R.target c.1 c.2 r.1 r.2) := by
  have ends := ((prepared_array V ha inner R s b φ hp c).choose_spec j).2.2
  exact ⟨ends.2, ends.1⟩

set_option maxHeartbeats 400000 in
/-- The installed gates form a single schedule, with one common
tag list and the separate terminal page of each marking. -/
def panelSchedule (order : ℕ) [NeZero order]
    (rampAxis : shape.Q) (commonCode : shape.Code) :
    (panel).OrdinarySchedule where
  shape := shape
  order := order
  ramp := 0
  rampAxis := rampAxis
  pure := (Fintype.equivFin shape.Q).symm
  code := Fin.cons (α := fun _ => shape.Code) commonCode fun _ => 0
  tag := Tag
  tags := tags
  raw := raw
  gate_eq _ := rfl

set_option maxHeartbeats 400000 in
/-- The ramp comes first, in the order used by the marked terminal walk. -/
theorem panelSchedule_axes (order : ℕ) [NeZero order]
    (rampAxis : shape.Q) (commonCode : shape.Code) :
    (panelSchedule menus pick V ha inner R s b φ hp c companion j₀ orders shape raw tags
      receipts probes link chart level ray expr order rampAxis commonCode).axes =
        Fin.cons (α := fun _ => shape.Q) rampAxis (Fintype.equivFin shape.Q).symm :=
  Fin.insertNth_zero' rampAxis (Fintype.equivFin shape.Q).symm

end
end SectionConjecture.LogBound.Plant.Readings
