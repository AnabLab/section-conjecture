import SectionConjecture.LogBound.TorusSelection.AtEntry
import SectionConjecture.LogBound.TorusSelection.OnePool
import SectionConjecture.LogBound.TorusSelection.RootRegistration

/-!
# The issue of the stage with its witnesses (G0)

`StageIssue` is the one witness of the issue at a packet, request and
alternative of an admitted stage, chosen when its arcs are chosen: the
representative root (`ArcPrototype`), its assigned page, the replay basis with
its fee quote, the entry test (at the stage: the `Booking`), and the label
terms with their costs, together with the equations of their construction.
`StageIssues` asks for one at every admitted packet; at the stage it is used
with the actual columns, origin, references, `ξc = σ.comp u₀` and the
scheduled entry.

Everything `CanIssue` asks for is a projection of the witness or a lemma about
it: registration (G1, `registered_of_issue`), the record (G2,
`record_of_receipt`), the positions (G3, `positions_of_issue`) and the limits
(G4, `limits_of_issue`). `can_issue_of_stage` assembles them.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable {Λ : Type} [Fintype Λ] {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}
variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))

attribute [local instance] beltGateSky

variable [DecidableEq Λ] (δ : a.TicketShift F levels e₀ he₀)

variable {v f δ}

/-- A reading in order at every element gives, at every ordinal, the
reading at the element of that ordinal. -/
theorem readInOrder.at_ordinal {A : Type} {count : ℕ} {ordinal : A ≃ Fin count}
    {ticket : Fin count → AtOrder.joint a F levels e₀ he₀ →+* qbar}
    {level : 1 ≤ b₀} {point : Fin count → A₁ →+* qbar}
    {lift : ∀ i, Receiver.Lift k₁ (point i) η} {incl : C.P.Cover B.ring →+* A₁}
    {input : Axes.Inputs d₁ E₁ I₁} {port : J₁ ↪ Λ}
    {p : A → HRead v} {chart : ∀ h, (p h).moving.Chart Λ}
    {depth : Λ → ℕ+} {W : Λ → ℝ} {ax : Bool ↪ Λ}
    {br : PrescribedBranch ℂ} {ρ : qbar →+* ℂ} {θ : Λ → Circle}
    (H : readInOrder v f δ ordinal ticket level point lift incl input port p chart depth W ax
      br ρ θ) (pos : Fin count) :
    OrderedReading v f δ (ticket pos) level (lift pos) incl input port
      ⟨p (ordinal.symm pos), chart (ordinal.symm pos)⟩ depth W ax br ρ θ := by
  have h := H (ordinal.symm pos)
  rwa [ordinal.apply_symm_apply] at h

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts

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

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree
open SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open Schanuel Presentation
open OAI.Analysis.Harmonic
open scoped Alphabet Grid
attribute [local instance] beltGateSky Clarity.holds

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
    {d₀ E : Subtype Pd} {Ng : Generators d₀} {Bt : Tests Ng}
    {live : LivePlan (admissible d₀ Bt.selection) E} {height degree rank : ℕ}
    {flag : ModuleFlag Kd (PeriodFlags.Ix height degree rank)}
    {panel : Panel 2 E.1 (PeriodFlags.Ix height degree rank)}
    {central : CentralPlan (admissible d₀ Bt.selection) E panel flag live}
    (columns : DisplayColumns central) (ξc : r.P.Cover Bᵣ.ring →+* ℂ)
    (refs : References m₀ ins)

open IssuedBelts TorusLevels.PreparedPlan.DirectCommon.IssuedBelts

variable {j i : ℕ} {pb : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
    {hi : pb.plan.threshold ≤ i}
    {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q}
    {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
    {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
      m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
      (SeedFrames.bottomProduct F.frames 1).val}
    {ν : Request (2 * f.π.a) a.d} {alt : pb.plan.Active}

set_option quotPrecheck false in
local notation "menu₁" => (ins.books j).entry ν (ins.pick j pb.plan i hi P ν alt) .H
set_option quotPrecheck false in
local notation "ticket₁" root:max =>
  refs.reference j i root.receipt.late.down root.receipt.ready.down

variable (origin : PageOrigin (F := F) ins columns) (atEntry : EntryTest m₀ ins columns ξc)
  (menu : PriceMenu q)

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- **Step A (page and design).** The root of the issue at one packet, request
and alternative, with the witnesses of its page and design. All clauses use the
single reference ticket of the receipt and the H entry `menu₁` of the book.

* The root (`ArcPrototype`: belts, receipt, actions) and its assigned page,
  whose program is the moving program of the belts (`names`).
* Registration: the plan origin at the ticket (`source`) and the registered
  table at every mark of both receipt lists (`arc`, `common`).
* The H design of the root's table equals the design of the entry (`design`);
  both menus of the belts are the bills of the entry (`menus`).
* Control of the day: `Controlled` (scalar program and pool, route mesh,
  source lengths and jets, readiness of the moving recipe, amplitude, order,
  depths `Sm`, `delta`, `error`, scalar weight bound, rate and row bounds), and
  the remaining equations of `Depths.atPitch` (`pitch`). -/
structure RootChoice where
  /-- The representative belts, receipt and actions. -/
  root : ArcPrototype m₀ ins ξc (pl := pb) (hi := hi) Ce pts refs ν alt
  /-- The assigned page of the root. -/
  page : AssignedPage columns
  /-- The moving program of the belts is the program of the page. -/
  names : PLift (page.Names root.belts.v)
  /-- The plan origin at the receipt ticket. -/
  source : PLift (origin (i := i) (ticket₁ root) page root.belts.v root.receipt.sources)
  /-- The registered table at every mark of the leading list. -/
  arc : PLift (∀ l h, (ticket₁ root).TableAt (v := root.belts.v) root.receipt.sources
    (root.receipt.registered.arc l h))
  /-- The registered table at every mark of the common list. -/
  common : PLift (∀ l h, (ticket₁ root).TableAt (v := root.belts.v) root.receipt.sources
    (root.receipt.registered.common l h))
  /-- The H design of the root's table is the design of the entry. -/
  design : PLift ((root.table.instructions 0).design root.length root.level ν alt .H =
    (menu₁).plan.design (menu₁).pick)
  /-- Both menus of the belts are the bills of the entry. -/
  menus : PLift (root.belts.m₁ = (cert.bills.input (menu₁).index).moving ∧
    root.belts.m₂ = (cert.bills.input (menu₁).index).scalar)
  /-- The data before the length. -/
  before : BeforeLength (a.r.round.k i : ℝ)
  /-- The analytic control of the day. -/
  controlled : PLift (Controlled m₀ ins ξc refs Ce pts root.belts root.receipt before)
  /-- The remaining equations of `Depths.atPitch`. -/
  pitch : PLift (root.belts.axes.dep.Ss = root.belts.axes.dep.Sm ∧
    root.belts.axes.dep.auxiliary = root.belts.axes.dep.Sm ∧
    root.belts.axes.dep.deep = root.belts.axes.dep.delta)

set_option maxHeartbeats 400000 in
/-- The price list of a booked certificate and clock (`BothLists.issue_ink`,
`TorusSelection/OnePool.lean`). -/
abbrev bookedList (c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar)
    (clock : ClockBound (F := F) c menu.list) : PriceList q menu.frames menu.scalar :=
  m₀.onProduct c menu.list menu.depth clock m₀.seed_discs.choose
    m₀.seed_discs.choose_spec.1

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- **The booked pool of the stage** (`BothLists.issue_ink`,
`TorusSelection/OnePool.lean`), fixed before the root: the certificate and clock of
the book, whose listed inputs are `ins` (so the whole certificate is retained, not
only its count), the same count, the rates of the one tariff at every band, and one
origin ink at `i` and `χ`, whose pool pays the scalar program. -/
structure BookedInk (i : ℕ) where
  /-- The booked certificate. -/
  c : PriceCert v (SourceTerms.of_frames z menu.frames 6) menu.scalar
  /-- Its clock. -/
  clock : ClockBound (F := F) c menu.list
  /-- The ordinary heights of the listing. -/
  T₀ : ℕ → ℝ
  /-- The listed inputs of the booked certificate are `ins`. -/
  listed : PLift ((⟨_, _, c, m₀.listed (bookedList m₀ menu c clock) c T₀⟩ :
    Σ s : SourceTerms, Σ t : ScalarFormats, Σ b : PriceCert v s t, PriceInputs q b) =
      ⟨_, _, cert, ins⟩)
  /-- The same count. -/
  count : PLift (c.quote.reservation.count = cert.quote.reservation.count)
  /-- The rates of `ins` are those of the one tariff. -/
  rates : PLift (∀ j, ins.rates j =
    (m₀.wireTariff (bookedList m₀ menu c clock) v j).table.rates)
  /-- The embedding of the origin ink. -/
  χ : k →+* qbar
  /-- The origin ink. -/
  ink : m₀.OriginInk (bookedList m₀ menu c clock) menu.depth ins i χ

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- **G0 (the issue of the stage).** The one witness at a packet, request and
alternative, chosen when the arcs are chosen: the root and page with their
witnesses (`RootChoice`), the replay basis of the issue, its fee quote
(`hasPrototype`: every arc of a label is a marking of one arc quoted at the
terminal estimate of the stage), the entry test (at the stage: worker-1's
`Booking`, with both forms, the width, the sources and their support, visits,
tests, room, band and the two fee clauses `InkPaid`, `ReservedBills`), and the
costs of the label terms (`geometryWith`: actual rates, pool, tariff), and the booked
pool (`BookedInk`) whose pool and tariff these are. -/
structure StageIssue extends RootChoice m₀ ins columns ξc refs origin (pb := pb) (hi := hi)
    (Ce := Ce) (pts := pts) (ν := ν) (alt := alt) where
  /-- The replay basis of the issue. -/
  basis : (issueOf m₀ ins columns ξc refs page root).ReplayBasis
  /-- The fee quote of every label. -/
  quoted : PLift basis.hasPrototype
  /-- The entry test (at the stage: the booking). -/
  booking : PLift (atEntry (issueOf m₀ ins columns ξc refs page root) basis)
  /-- The costs of the label terms. -/
  costs : PLift ((issueOf m₀ ins columns ξc refs page root).geometryWith basis.extra
    basis.terms 0 0)
  /-- The booked pool (`BothLists.issue_ink`). -/
  booked : BookedInk m₀ ins menu i
  /-- The scalar program of the issue uses the booked pool. -/
  pool : PLift ((issueOf m₀ ins columns ξc refs page root).pair.scalar.P = booked.ink.pool)
  /-- The tariff of every label is the one tariff of the booked list at `j`. -/
  tariff : PLift (∀ lab, (basis.terms lab).tariff =
    m₀.wireTariff (bookedList m₀ menu booked.c booked.clock) v j)

set_option maxHeartbeats 400000 in
/-- At every admitted packet there is the witness of the issue for every
request and alternative. The hypotheses are those of `CanIssue`. -/
def StageIssues (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
    ∀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Nonempty (StageIssue m₀ ins columns ξc refs origin atEntry menu (pb := b) (hi := hi)
        (Ce := Ce) (pts := pts) (ν := ν) (alt := alt))

section

variable {origin atEntry menu}

set_option maxHeartbeats 400000 in
/-- **G1 (registration).** The issue of the witness is registered at the
origin and at every reference of the stage. -/
theorem registered_of_issue
    (s : StageIssue m₀ ins columns ξc refs origin atEntry menu (pb := pb) (hi := hi)
      (Ce := Ce) (pts := pts) (ν := ν) (alt := alt))
    (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i) :
    (issueOf m₀ ins columns ξc refs s.page s.root).Registered origin
      (refs.reference j i late ready) :=
  register_original_lists m₀ ins columns ξc refs origin s.root s.page s.names.down
    s.source.down s.arc.down s.common.down late ready

set_option maxHeartbeats 400000 in
/-- **G2 (record).** The fixed record of the issue of any root follows from
its `Receipt`: the lists of the issue are those of the receipt at the
inverse receipt order, so `Rows` gives `SourceRows`, and the original and
line tests are read at that index. The positions are an input. -/
theorem record_of_receipt (page : AssignedPage columns)
    (root : ArcPrototype m₀ ins ξc (pl := pb) (hi := hi) Ce pts refs ν alt)
    (roles : (issueOf m₀ ins columns ξc refs page root).Positions) :
    (issueOf m₀ ins columns ξc refs page root).Record refs := by
  refine ⟨root.receipt.late.down, root.receipt.ready.down, fun l => ?_,
    fun l _ => root.receipt.originalArc.down l _,
    fun l _ => root.receipt.originalCommon.down l _,
    fun l _ t => root.receipt.lineArc.down l _ t,
    fun l _ t => root.receipt.lineCommon.down l _ t,
    fun t => root.receipt.start.down t, roles⟩
  obtain ⟨σA, σB, θA, θB, brA, brB, hA, hB, lead, inside⟩ := root.receipt.rows.down l
  exact ⟨σA, σB, θA, θB, brA, brB, hA, hB,
    TraceCharts.SeedLines.readInOrder.at_ordinal (ordinal := root.receipt.order.arc l)
      (ticket := sheetLeft (pl := pb) (hi := hi) (rq := ν) (alt := alt) m₀ ins ξc Ce pts l)
      (lift := liftLeft (pl := pb) (hi := hi) (rq := ν) (alt := alt) m₀ ins ξc Ce pts l) lead,
    TraceCharts.SeedLines.readInOrder.at_ordinal inside⟩

set_option maxHeartbeats 400000 in
/-- **G3 (positions).** The coordinate orders of both original charts of the
issue agree with its axes at every label (`IssuePair.Roles`,
`TorusSelection/ReplayInputs.lean`).

How to start. `pairPhysical` (`TorusSelection/IssuePair.lean`) and `physical`
(`TorusSelection/PhysicalList.lean`) build the two lists of the issue from
`c.root.belts`: the arc list of a label is `c.root.belts.lead l` with
`order := (c.root.belts.arc l).order`, read at the ordinal
`(c.root.receipt.order.arc l).symm h`; the common list likewise from
`inside`, `common` and `order.common`. The axes are `c.root.belts.axes`.
* The fields `aMoving` … `bPhase` are the fields of the placements
  `c.root.belts.arc l` and `c.root.belts.common l` (`BeltRows.Position`,
  `PriceChange/BeltPosition.lean`), with `σ = alt.1.exponent`.
* `aAxis`, `aOrder`, `aRoutes`, `aInputs`, `aCover`, `aMesh` (and the `b`
  versions) are the fields `axis`, `order_eq`, `routes`, `inputs`, `cover`,
  `mesh` of `BeltRows` (`PriceChange/BeltForms.lean`) at the reindexed ordinal.
* `arcMesh` and `arcPitch` compare the scalar axes of the arc list with the
  reading `ℓ` of the scalar program `c.root.belts.s₀`. -/
theorem positions_of_issue
    (c : RootChoice m₀ ins columns ξc refs origin (pb := pb) (hi := hi)
      (Ce := Ce) (pts := pts) (ν := ν) (alt := alt)) :
    (issueOf m₀ ins columns ξc refs c.page c.root).Positions := by
  sorry

set_option maxHeartbeats 400000 in
/-- **G4 (limits).** The issue of the witness satisfies `IssuePair.Limits`
(`TorusSelection/ReplayInputs.lean`) for some bounds on lengths and jets.

How to start. The docstring of `IssuePair.Limits` lists where each bound comes
from. The moving program, scalar program, amplitude and axes of the issue are
those of `c.root.belts` (see `physical`, `PhysicalList.lean`).
* The two menu equalities are `c.menus` with `IssuedBelts.hm`, `hm'`.
* The amplitude, `ord.em`, `Sm`, `delta`, `error`, the scalar depth bound,
  `Ready`, the scalar cusp family and the source lengths and jets are clauses
  of `c.controlled` (`Controlled`, `TorusSelection/BeltOffers.lean`), with
  `length := c.before.length` and `jets := c.before.jets`.
* The letters of `Controlled` are those of the root's table; `c.design`
  identifies them with the letters of the entry used in `Limits`. The row
  bound is the last clause of `Controlled`. -/
theorem limits_of_issue
    (c : RootChoice m₀ ins columns ξc refs origin (pb := pb) (hi := hi)
      (Ce := Ce) (pts := pts) (ν := ν) (alt := alt)) :
    ∃ length jets, (issueOf m₀ ins columns ξc refs c.page c.root).Limits length jets := by
  sorry

end

set_option maxHeartbeats 400000 in
/-- The stamped book can issue wherever the witnesses exist: the issue of the
witness with the stamp of its basis. -/
theorem can_issue_of_stage {j i : ℕ}
    (h : StageIssues m₀ ins columns ξc refs origin atEntry menu j i) :
    CanIssue m₀ ins columns ξc refs origin (fromEntry m₀ ins columns ξc atEntry) j i := by
  intro w₀ G₁ b packet prepared hi active accurate P Ce pts ν alt
  refine (h w₀ G₁ b packet prepared hi active accurate P Ce pts ν alt).elim fun s => ?_
  have record := record_of_receipt m₀ ins columns ξc refs s.page s.root
    (positions_of_issue m₀ ins columns ξc refs s.toRootChoice)
  refine (limits_of_issue m₀ ins columns ξc refs s.toRootChoice).elim
    fun length hl => hl.elim fun jets limits => ?_
  refine ⟨⟨issueOf m₀ ins columns ξc refs s.page s.root, s.basis.stamp⟩,
    registered_of_issue m₀ ins columns ξc refs s, ?_⟩
  exact ⟨record.late, record.ready, record.sources, record.arc, record.common,
    record.arcLine, record.commonLine, record.start, record.roles, length, jets, limits,
    s.basis.extra, s.basis.terms, s.costs.down, rfl, s.basis, s.booking.down, s.quoted.down,
    rfl, rfl, rfl⟩

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
