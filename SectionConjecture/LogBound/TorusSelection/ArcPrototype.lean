import SectionConjecture.LogBound.TorusSelection.RecordedDay

/-!
# The H reading fixed before all replicas and windows
-/

set_option autoImplicit false


namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}

open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}
open MarkedDraws AffinePackets.Graph.Extensions TorusExpansion.Interpolation
attribute [local instance] Packet.ground Packet.tower

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r}
  [Fintype ϑ] [Nonempty ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]
  [Module.Finite (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]
  [Module.Free (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)] [Nontrivial (r.P.Cover Bᵣ.ring)]
  [IsDomain Bᵣ.ring] [Algebra.Etale (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring)]

attribute [local instance] TraceCharts.SpreadSheets.domain
open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite


variable {st : SourceTerms} {tf : ScalarFormats} {q : WorkingAt z}
    {v : BudgetAt z} {cert : PriceCert v st tf}
    (m₀ : ModelCert r C Ls F Menus (SeedFrames.bottomProduct F.frames 1).val q)
    (ins : PriceInputs q cert)

open PreparedPlan PreparedPlan.DirectCommon

open TorusExpansion.Interpolation PriceChange.RoleSlots SeedLines SeedLines.AtOrder
open MovingGates SeedEstimates.ArchSlice VolumeComparison Puiseux
open HodgeBounds.FourierGates
attribute [local instance] JointPlan.Centres.fibreFintype
attribute [local instance] JointPlan.Centres.LiftPairing.fibreNonempty

namespace HReading

variable (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : pl.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T₀ : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {η : ℝ} {n j₀ : ℕ}
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}
    (b₁ : IssuedBelts pl hi P T₀ η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt)

local notation "cover" => r.P.Cover Bᵣ.ring
local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a
local notation "levels₁" => (fun _ : ϑ => ins.top i)
set_option quotPrecheck false in
local notation "order₁" => (Ls.family F.frames).orderUpTo (ins.top i)
local notation "dvd₁" =>
  Ls.dvd_orderUpTo F.frames levels₁ (top := ins.top i) (fun _ => le_rfl)
local notation "tower" => AtOrder.joint Ls F.frames levels₁ order₁ dvd₁
set_option quotPrecheck false in
local notation "five₁" =>
  (fun u y => (ins.books j).templates (u, ins.pick j pl.plan i hi P u y))
set_option quotPrecheck false in
local notation "hk₁" => one_lt_two.trans_le (P.two (q.w j).w)
set_option quotPrecheck false in
local notation "pairing" => pts.2.2.2.2.2
set_option quotPrecheck false in
local notation "Z₁" => (pairing).1
set_option quotPrecheck false in
local notation "iz₁" => (pairing).2.1
set_option quotPrecheck false in
local notation "baseA" => (pairing).2.2.1
set_option quotPrecheck false in
local notation "baseB" => (pairing).2.2.2.1
set_option quotPrecheck false in
local notation "twist" => pts.1.toRingEquiv.toRingHom
set_option quotPrecheck false in
local notation "href" => pts.2.2.2.1
local notation "ord₁" l:max =>
  issueOrder Ls (fun _ _ => F.frames) (fun _ _ => levels₁) (fun _ _ => order₁)
    (fun _ _ => dvd₁) five₁ ξc rq alt (Z₁ l) (fun _ => 0) hk₁ (iz₁ l)
local notation "win₁" l:max =>
  issueWindows Ls (fun _ _ => F.frames) (fun _ _ => levels₁) (fun _ _ => order₁)
    (fun _ _ => dvd₁) five₁ ξc rq alt (Z₁ l) (fun _ => 0) hk₁ (iz₁ l) b₁.w₀
local notation "ordA" l:max => (ord₁ l) (baseA l)
local notation "ordB" l:max => (ord₁ l) (baseB l)
local notation "cnt₁" => sheetCount Ls F.frames levels₁ order₁ dvd₁ b₁.w₀
set_option quotPrecheck false in
local notation "len₁" =>
  (pl.plan.issuedCounts P hi (pl.calendar i hi) (T₀.instructions 0)).len n j₀ rq alt
local notation "ys₀" => m₀.site.S.b
set_option quotPrecheck false in
local notation "inc₁" =>
  (fun j : (ys₀).J => Sum.inr (Sum.inl ((ys₀).index j) : Δ₁))
set_option quotPrecheck false in
local notation "free₁" =>
  (fun j : (ys₀).J => wire_free (Sum.inl ((ys₀).index j) : Δ₁))
local notation "argsR" => m₀.site.right.r ∘ m₀.site.right.coord
local notation "incl" => fromCover m₀.site.patch.plus.toRingHom cover

open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky

variable (refs : References m₀ ins)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The actual last actions of the leading rows. The unit array in
`lastRows` is a placeholder. Here the terminal units and output permutations
are the ones read by `BeltRows.registered_reset` on this very list. -/
structure ArcActions where
  units : ∀ l, (b₁.lead l).A →
    Air (b₁.lead l).Y (b₁.lead l).L (b₁.M n × scalarPage b₁.s₀ b₁.m₀ n)
  reset : ∀ l, (b₁.lead l).A → Equiv.Perm b₁.v.Y
  last : ∀ l, (b₁.lead l).T = (b₁.lead l).resetActions (units l) (reset l)
  mesh : ∀ l, (b₁.lead l).depth ∘ (b₁.lead l).ξ = b₁.s₀.ℓ.e
  depth : ∀ l, (b₁.lead l).S ∘ (b₁.lead l).ξ = b₁.s₀.ℓ.S

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Trchoice 371–425. A representative issued pair, fixed for this packet,
request and alternative before any replica. The label selects the arc on
this pair. Its order, chart and tickets give the planted reading. Only
the representative supplies the format for that reading. -/
structure ArcPrototype (ν : Request (2 * f.π.a) a.d) (y₁ : pl.plan.Active) where
  level : ℕ
  length : ℕ
  table : Prescriptions (2 * f.π.a) a.d pl.plan.Active
  belts : IssuedBelts pl hi P table (z.δ / 100) Δ₁ ins.r₀
    (TorusLevels.ruleCharge m₀.site.Q).value length level ν y₁
  receipt : Receipt m₀ ins ξc Ce pts belts refs
  actions : ArcActions m₀ ins belts

variable (root : ArcPrototype m₀ ins ξc (hi := hi) Ce pts refs rq alt)

set_option maxHeartbeats 400000 in
/-- The one order read in `DayAssembly`, in the numbering of the original
sheet. At the experiment the seat is supplied by the original marking at
that ordinal. It is independent of the chosen replica and window. -/
def ArcPrototype.order {Ω : Type*} (l : P.Label) (seat : Fin (ordA l).marks → Ω) :
    ArcOrder F.frames levels₁ (a.r.round.k i : ℝ) root.belts.J₀ root.belts.α₀
      (ordA l).marks Ω :=
  root.receipt.registered.atArc l (root.actions.units l) (root.actions.reset l)
    (root.receipt.order.arc l).symm (root.actions.mesh l) (root.actions.depth l) seat

variable (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁)

set_option maxHeartbeats 400000 in
/-- Compare one label in original mark order. Windows can have different
lengths, and the letters can have different digits and terminal units.
The slot numbers, wire ports, both programs and the registered ticket at
an ordinal all refer to the same mark as in the planted order. -/
def SameArc (l : P.Label) : Prop :=
  let A := b₁.lead l
  let A₀ := root.belts.lead l
  A.Y = A₀.Y ∧ HEq A.vars A₀.vars ∧
  A.L = A₀.L ∧ HEq A.field A₀.field ∧ HEq A.number A₀.number ∧
  HEq A.φ A₀.φ ∧ HEq A.depth A₀.depth ∧ HEq A.S A₀.S ∧
  HEq A.ax A₀.ax ∧ HEq A.ξ A₀.ξ ∧ HEq A.slot A₀.slot ∧
  HEq A.wind A₀.wind ∧ HEq A.shift A₀.shift ∧
  HEq (b₁.arc l).order (root.belts.arc l).order ∧
  ∀ h : Fin (ordA l).marks,
    let x := (rc.order.arc l).symm h
    let x₀ := (root.receipt.order.arc l).symm h
    HEq (A.p x) (A₀.p x₀) ∧ HEq (A.b x) (A₀.b x₀) ∧
    HEq (rc.registered.arc l x) (root.receipt.registered.arc l x₀) ∧
    HEq (ac.reset l x) (root.actions.reset l x₀)

set_option maxHeartbeats 400000 in
/-- Restriction of the fixed preparation at a new length. Keep both
original sources, the layout and the exact scalar pool. The day and
digit fields of `OccurrenceFormat` need not coincide. -/
def Restricts : Prop :=
  b₁.J₀ = root.belts.J₀ ∧ b₁.α₀ = root.belts.α₀ ∧
  b₁.η = root.belts.η ∧ b₁.η' = root.belts.η' ∧
  b₁.B₀ = root.belts.B₀ ∧ HEq b₁.finiteB root.belts.finiteB ∧ HEq b₁.ι₁ root.belts.ι₁ ∧
  HEq b₁.v root.belts.v ∧ HEq b₁.s₀ root.belts.s₀ ∧
  b₁.axes = root.belts.axes ∧ HEq rc.sources root.receipt.sources ∧
  ∀ l, SameArc m₀ ins ξc Ce pts b₁ refs root rc ac l

set_option maxHeartbeats 400000 in
/-- The plan-specific comparison. At the application this identifies
the prescribed diagrams at `refs.reference j i rc.late rc.ready`, the
prepared reference word, its hot openings and single-frame incidences
with the plan and `Moving.ofPage` used on both tables of `rc`. Check the
actual reset of the same `ArcActions` at each original ordinal. This is an
input to the reduction and remains available to the measured consumer. -/
abbrev PageTest :=
  ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {i : ℕ} {hi : b.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    {T η n j₀ ν alt} (bs : IssuedBelts b hi P T η Δ₁ ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt),
      Receipt m₀ ins ξc Ce pts bs refs → ArcActions m₀ ins bs → Prop

variable (install : PageTest m₀ ins ξc refs)

set_option maxHeartbeats 400000 in
/-- A single family chosen for the packet before the replica index.
The producer installs the reference page at the representative as well
as at each later restriction. -/
structure Prototypes (pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime)
    (hi : pl.plan.threshold ≤ i) where
  arc : ∀ ν alt, ArcPrototype m₀ ins ξc (pl := pl) (hi := hi) Ce pts refs ν alt
  page : ∀ ν alt, install Ce pts (arc ν alt).belts (arc ν alt).receipt (arc ν alt).actions

set_option maxHeartbeats 400000 in
/-- Each day retains its own fit, deadline and two physical windows. On
the leading list it retains the comparison at every original ordinal
with the same fixed prototype, including the actual registered table. -/
def recordOrder (arcs : Prototypes m₀ ins ξc Ce pts refs install pl hi)
    {T η n j₀ ν alt} (day : HDay pl hi P T η Δ₁ ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt) : Prop :=
  ∃ (bs : IssuedBelts pl hi P T η Δ₁ ins.r₀
        (TorusLevels.ruleCharge m₀.site.Q).value n j₀ ν alt)
      (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs),
    bs.day = day ∧ install Ce pts bs rc ac ∧
      Restricts m₀ ins ξc Ce pts bs refs (arcs.arc ν alt) rc ac

set_option maxHeartbeats 400000 in
/-- One family witnesses all indices of the actual registered H blocks. -/
def recordedOrder (lifts : ℕ+) (V₀ : IntermediateField ℚ qbar) [FiniteDimensional ℚ V₀]
    (j : ℕ) (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime) (i : ℕ)
    (hi : b.plan.threshold ≤ i) (P : Packet a.r q.E q.D z.B
      (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W q.t i (q.w j).w.q)
    (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
    (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val)
    (c : b.DirectCommon (SpreadSheets.Base (r.P.fromSpread Bᵣ.ring)) lifts i hi P a.d)
    (_ : c.Ordinary) (h : c.HBlocks (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value V₀) : Prop :=
  ∃ arcs : Prototypes m₀ ins ξc Ce pts refs install b hi,
    h.Keeps (recordOrder m₀ ins ξc Ce pts refs install arcs)

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
