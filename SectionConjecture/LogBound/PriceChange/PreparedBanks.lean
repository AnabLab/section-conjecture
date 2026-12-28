import SectionConjecture.LogBound.PriceChange.PreparedPanel
import SectionConjecture.LogBound.PriceChange.ReferenceDigits
import SectionConjecture.LogBound.PriceChange.ReplicaBanks
import SectionConjecture.LogBound.CatalogueLevels.PacketOrder

/-!
# The prepared array on the issued grid

Trchoice 371–425 and trmean 190–222. The bank at a raw position
is determined by the marking, the window and the terminal units.
The reference digits use the prescribed link of the same marking.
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

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {Z : Type} {E : Z → Type} [∀ z, Fintype (E z)]
  {ι : ∀ z, E z → Type} [∀ z y, Finite (ι z y)]
  {η J G : ℝ} {M : Z → ℕ} {entry₀ : ∀ ν j, Γ i → Fin (n ν j) → Z}

open SeedEstimates.ArchSlice BoundaryCosts.Physical MeasuredFlags

open Schanuel Presentation Circuit CAT Window
open LeafPlacement LeafTemplates ScalarSteps PriceChange
open Grid (ScaleCap)
open Arith PeriodBounds.ExactCosts

variable (V : MarkedArray a ι w η J
    (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)) e G M entry₀)
  (ha : 0 < (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)))
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ,
    ‖z‖ ≤ Real.exp (-w.C * (((k i) ^ 2 : ℕ) : ℝ)) → z ∈ specDom ((((k i) ^ 2 : ℕ) : ℝ) ^ β))
  [Nonempty (Γ i)]
  {m : ℕ} {Y : Type}
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a (V.issue ha inner) e X (PassiveWindows.allowance σ B))
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (a := a) (u := u) (k := k) (Γ := Γ) (i := i) (σ := σ) (B := B)
    (n := n) (w := w) (p₀ := V.issue ha inner) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
  (hp : Prepared (u := u) (a := a) (Γ := Γ) (k := k) (i := i) (σ := σ) (B := B)
    (p₀ := V.issue ha inner) R s b)
  (c : Request h d × Test)

variable {E : ℕ} (jobs : V.JobsWithin c E)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (j₀ : ℕ)
    {L : ℕ} (orders : SharedOrders (((k i) ^ 2 : ℕ) : ℝ) L) (extra : ℕ)
    (gate :
      let H := transportModes a.c orders m extra
      ∀ j, H.post ◇ ((groups R s b φ c).v j).Y.post ⇝ H.post ◇ ((groups R s b φ c).v j).Y.post)
    (input : PairPlan.Input)
    (hm : ∀ j, ((V.pairAt c) j).moving.prep.meal.menu = input.moving)
    (hm' : ∀ j, ((V.pairAt c) j).scalar.prep.meal.menu = input.scalar)
    (hl : ∀ j, ((V.pairAt c) j).moving.prep.anc.form = input.left)
    (hr : ∀ j, ((V.pairAt c) j).scalar.prep.anc.form = input.right)
    {depth time : ℕ} {W : Fin (count (Γ i) n c) → Type} [∀ j, PeriodBounds.Alphabet (W j)]
    [∀ j, AddCommGroup (W j)] {x y : ∀ j, a.c.fuel.A (W j)}
    (link : ∀ j, Link (((V.pairAt c) j).seed ha inner) (x j) (PassiveWindows.allowance σ B))
    (chart : ∀ j, FlagMetric.RayCharts (W j))
    (level : ∀ j, (chart j).depth = PairPlan.rayDepth depth c.2)
    (ray : ∀ j, (chart j).ray a.c.fuel.A ScaleCap.l (time * ScaleCap.width) = y j)
    (expr : ∀ j, let r := entry (Γ i) n c j
      (R.test c.1 c.2 r.1 r.2).expr =
        .perm (link j).e.toEquiv ((chart j).expr J (time * ScaleCap.width)))
    {I : Type} {costs : I → List ℝ}
    (plan : PairPlan input.moving input.scalar costs E E (σ / 4)) (pick : I)
    (cost : costs pick = input.widths depth time J c.2 ())

open VolumeComparison Puiseux Groups
attribute [local instance] WindowErrors.Arch.nonzero
open MarkedArray.Installation LeafGates ArchOutput

variable (tbl : PriceRows.ProgramTerms h d Y)
  (P : ℕ → Y → ℕ)
  (size : ∀ l ν y, len l ν y = (tbl.marks m ν y : ℕ) * P l y)
  (marks : ∀ c : Request h d × Test, (tbl.marks m c.1 (alt c.1) : ℕ) = count (Γ i) n c)
  (l : ℕ) {J₀ K : Type} [Fintype J₀] [Field K] [NumberField K] {o : ℕ}
  (route : ChartRoute V c J₀ K o)

local notation "panel₀" => preparedPanel V ha inner R s b φ hp c jobs d₀ j₀ orders extra
  gate input hm hm' hl hr link chart level ray expr plan pick cost
local notation "digits₀" => referenceDigits (r := m) V ha inner c orders extra input hm hm' hl hr
  link chart level plan pick cost (m + 3)

variable (hw : ∀ j, (((V.pairAt c j).moving.page η (m + 3)).prod
      ((transportModes a.c orders m extra).toReg.prod (scalarPage (V.pairAt c j).scalar (m + 3)))).Dyadic)
    (last : GrowthBudget K route.p)
    (units₀ : ∀ j, Air J₀ K ((transportModes a.c orders m extra).toReg (sel (u.index l)) ×
      scalarPage (V.pairAt c j).scalar (m + 3) (sel (u.index l))))
    [width : NeZero (P (sel (u.index l)) (alt c.1))]

set_option maxHeartbeats 400000 in
/-- The arithmetic array at any raw day, using the original calendar sizes.
No stabilized window count, cast, disk or phase is used here. -/
def packetBanks (day : ℕ) [NeZero (P day (alt c.1))] (sizes : ℕ → ℕ+)
    (terminal : ∀ j, Air J₀ K ((transportModes a.c orders m extra).toReg day ×
      scalarPage (V.pairAt c j).scalar (m + 3) day)) :=
  arithmeticBanks η (fun j => (V.pairAt c j).moving) (fun j => (V.pairAt c j).scalar)
    (m + 3) (transportModes a.c orders m extra).toReg (P day (alt c.1))
    (fun i => (sizes i : ℕ)) hm hm'
    (scaled_pair_fits plan.fit (zero_lt_one.trans (one_lt_two.trans_le a.c.large)))
    (.leaf pick) plan.q plan.hc plan.K plan.hz digits₀ hw day route.q route.χ route.φ terminal
    route.S last route.slot route.wind route.shift
    (packetOrder (size day c.1 (alt c.1)) (marks c))

set_option maxHeartbeats 400000 in
/-- The cutback is evaluated at the same arithmetic time and ordered
by the raw packet. Use the calendar in `PriceSequence.issued_positions`
for the entire sequence of sizes. -/
def OnPacket : Prop :=
  ∀ {κ ξ : ℝ} (cal : WindowCalendar w κ ξ), κ = (((k i) ^ 2 : ℕ) : ℝ) →
    ξ = e c.1 c.2 → HEq (s.V c) cal → len (sel (u.index l)) = s.L →
    ∀ (unit : (panel₀).Terminal J₀ K l), HEq unit units₀ →
      HEq ((panel₀).cutbackBanks route l unit (Equiv.refl _) last)
        (packetBanks V ha inner c orders extra input hm hm' hl hr link chart
          level plan pick cost tbl P size marks route hw last (sel (u.index l))
          (cal.raw m).size units₀)

set_option maxHeartbeats 400000 in
/-- Use the fixed digit array and the two stable order projections.
The only action to identify separately is the terminal one. -/
theorem prepared_on_packet :
    OnPacket V ha inner R s b φ hp c jobs d₀ j₀ orders extra gate input hm hm' hl hr
      link chart level ray expr plan pick cost tbl P size marks l route hw last units₀ := by
  intro κ ξ cal hk he hv stable unit hu
  subst κ ξ
  obtain rfl := eq_of_heq hv
  let perm := finCongr (congrFun (congrFun stable c.1) (alt c.1))
  have h := s.packet_order tbl P size marks l stable c
  have changeLength {L : ℕ} (e : L = s.L c.1 (alt c.1)) :
      HEq ((panel₀).cutbackBanks route l unit (Equiv.refl _) last)
        ((panel₀).cutbackBanks route l unit (finCongr e) last) := by
    subst L
    rfl
  refine HEq.trans (changeLength (congrFun (congrFun stable c.1) (alt c.1))) (heq_of_eq ?_)
  refine (panel₀).replica_banks route l unit perm last digits₀ hw units₀
    (packetOrder (size (sel (u.index l)) c.1 (alt c.1)) (marks c)) rfl h.1 ?_ hu h.2.1 h.2.2
  let a₀ := prepared_array V ha inner R s b φ hp c
  exact ofReference_digits V ha inner c (s.V c) b.height (φ c) (b.disks c)
    (s.order c) a₀.choose jobs d₀ (signal_pos (one_lt_two.trans_le a.c.large) m)
    (angle v.stage.setup sel u j₀) R.tolerance orders extra gate input hm hm' hl hr
    link chart level ray (fun j => ((a₀.choose_spec j).1.trans (congrArg
      (JointCast.warm (fest a.c.fuel.ink (V.issue ha inner).M)
        (fest a.c.fuel.ink (((V.pairAt c) j).seed ha inner).M')
        (((V.pairAt c) j).seed ha inner).d (((V.pairAt c) j).seed ha inner).d' b.cast.n) (expr j))))
    plan pick cost

end
end SectionConjecture.LogBound.Plant.Readings
