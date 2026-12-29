import SectionConjecture.LogBound.TorusSelection.PaidTail
import SectionConjecture.LogBound.TorusSelection.PageAssignment

/-!
# The two original lists of an H issue and its day packages

The common object of the two halves of `HReading.IssueAt`. Before the replica, a packet,
request and alternative fix an `IssuePair`: the assigned page and the two physical lists,
the arc list of `PhysicalIssue` and the common list at the ordinals of the common order,
with the same moving and scalar programs, axes and sources. At a length, an
`IssuePackage` carries the issued belts, the receipt and the terminal actions whose two
physical lists are those of the pair. The page assignment is read from the pairs.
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

variable {j : ℕ} {pl : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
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

local notation "Δ₁" => Division.Slots e.Y e.Y f.π.a
set_option quotPrecheck false in
local notation "ordA" l:max =>
  marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l
set_option quotPrecheck false in
local notation "ordB" l:max =>
  marksRight (pl := pl) (hi := hi) (rq := rq) (alt := alt) m₀ ins ξc Ce pts l

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The data written on the common list of an issue, indexed by the ordinal of the
common order. These are the fields of `ArcList` with the common positions in place of
the arc positions and without terminal actions. -/
structure CommonList {Sd : Type} {hall : Sd → MarkedSystems.Hall}
    (frames : ∀ t, MarkedCharts.SeedFrames (hall t)) (levels : Sd → ℕ)
    {B : Type} [Fintype B] {ι : B → Type} [∀ t, Finite (ι t)]
    {κ J α : ℝ} (moving : Moving ι κ J α) (Δ : Type) (slots marks : ℕ) where
  /-- The coordinates of the common wire. -/
  Y : Type
  [vars : Fintype Y]
  /-- The number field of the arithmetic letters. -/
  L : Type
  [field : Field L]
  [number : NumberField L]
  /-- The embedding of the letters. -/
  φ : L →+* qbar
  /-- The depth of each coordinate. -/
  depth : Y → ℕ+
  /-- The size of each coordinate. -/
  S : Y → ℝ
  /-- The two moving axes. -/
  ax : Bool ↪ Y
  /-- The two scalar axes. -/
  ξ : Bool ↪ Y
  /-- The slot of each coordinate. -/
  slot : Y ↪ Fin slots
  /-- The winding of each coordinate. -/
  wind : Y → ℕ+
  /-- The phase shift of each coordinate. -/
  shift : Y → Circle
  /-- The common positions. -/
  order : PriceChange.RoleSlots.Common Δ ≃ Y
  /-- The reading at each ordinal. -/
  p : Fin marks → HRead moving
  /-- The chart at each ordinal. -/
  b : ∀ h, (p h).moving.Chart Y
  /-- The registered ticket at each ordinal. -/
  ticket : ∀ h, HRead.Registered frames levels (v := moving) (Y := Y) ⟨p h, b h⟩

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- Both physical lists of an issue: the physical issue with its arc lists, and the
common list of every label, on the same moving program. -/
structure PhysicalPair (labels : Type) (marks marksB : labels → ℕ)
    (Δ : Type) (o d r₀ : ℕ) (exponent charge : ℝ) (κ : ℝ)
    (level : ℕ) (lines : SeedLines r)
    (frames : ∀ t, MarkedCharts.SeedFrames (lines.line t).cage.W)
    extends PhysicalIssue labels marks Δ o d r₀ exponent charge κ level lines frames where
  /-- The common list of each label. -/
  common : ∀ l, CommonList frames (fun _ => level) moving Δ (o + d) (marksB l)

set_option quotPrecheck false in
local notation "pair₁" =>
  PhysicalPair P.Label (fun l => (ordA l).marks) (fun l => (ordB l).marks) Δ₁
    (pl.plan.params i P).ordinary (pl.plan.params i P).privateDim ins.r₀
    alt.1.val.val.1 (TorusLevels.ruleCharge m₀.site.Q).value (a.r.round.k i : ℝ)
    (ins.top i) Ls F.frames

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI

set_option maxHeartbeats 400000 in
/-- Both physical lists of a day: `physical`, and the inside rows of every label at the
inverse common order of the receipt, with their registered tickets. -/
def pairPhysical (rc : Receipt m₀ ins ξc Ce pts b₁ refs) (ac : ArcActions m₀ ins b₁) :
    pair₁ where
  toPhysicalIssue := physical m₀ ins ξc Ce pts b₁ refs rc ac
  common l :=
    let A := b₁.inside l
    let index := (rc.order.common l).symm
    { Y := A.Y, vars := A.vars, L := A.L, field := A.field, number := A.number,
      φ := A.φ, depth := A.depth, S := A.S, ax := A.ax, ξ := A.ξ,
      slot := A.slot, wind := A.wind, shift := A.shift, order := (b₁.common l).order,
      p := fun h => A.p (index h), b := fun h => A.b (index h),
      ticket := fun h => rc.registered.common l (index h) }

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- An assigned page and both physical lists on that page. -/
structure PageWithPair (Page Lists : Type*) where
  page : Page
  pair : Lists

set_option maxHeartbeats 400000 in
/-- The unwindowed issue of a packet, request and alternative, fixed
before the replica. -/
abbrev IssuePair := PageWithPair (AssignedPage columns) pair₁

variable {m₀ ins columns ξc Ce pts}

set_option maxHeartbeats 400000 in
/-- The registration of both lists of an issue at a reference `p₀`: the page names the
moving program, the origin of the page holds for the sources, and every arc and common
ticket is computed in its registered table. -/
def IssuePair.Registered (origin : PageOrigin (F := F) ins columns)
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))
    (p₀ : Ls.RegisteredFrames F.frames (fun _ => ins.top i)
      ((Ls.family F.frames).orderUpTo (ins.top i))
      (Ls.dvd_orderUpTo F.frames (fun _ => ins.top i) (top := ins.top i) (fun _ => le_rfl))) :
    Prop :=
  letI := pr.pair.finiteB
  letI := pr.pair.finiteI
  pr.page.Names pr.pair.moving ∧ origin p₀ pr.page pr.pair.moving pr.pair.sources ∧
    (∀ l h, p₀.TableAt (v := pr.pair.moving) pr.pair.sources ((pr.pair.list l).ticket h)) ∧
    ∀ l h, p₀.TableAt (v := pr.pair.moving) pr.pair.sources ((pr.pair.common l).ticket h)

variable (m₀ ins columns ξc Ce pts)

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A replay of a given issue on one day. -/
structure ReplayData (Belts : Type*) (Read Actions : Belts → Type*)
    (Equal : ∀ bs, Read bs → Actions bs → Prop) where
  bs : Belts
  rc : Read bs
  ac : Actions bs
  same : Equal bs rc ac

set_option maxHeartbeats 400000 in
/-- The issued belts, receipt and actions must give both lists of the
issue in the original order. -/
abbrev IssuePackage
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))
    (T : Prescriptions (2 * f.π.a) a.d pl.plan.Active) (η : ℝ) (n j₀ : ℕ) :=
  ReplayData
    (IssuedBelts pl hi P T η Δ₁ ins.r₀ (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt)
    (fun bs => Receipt m₀ ins ξc Ce pts bs refs)
    (fun bs => ArcActions m₀ ins bs)
    (fun bs rc ac => pairPhysical m₀ ins ξc refs Ce pts bs rc ac = pr.pair)

variable (lifts : ℕ+) {Fare : ℝ → Type 1} (invoice : PaymentTest m₀ ins ξc refs Fare)
    (origin : PageOrigin (F := F) ins columns) (trial : PageTest m₀ ins ξc refs)

set_option maxHeartbeats 400000 in
set_option hygiene false in
set_option quotPrecheck false in
/- The type of a family of issues: an issue at some packets, requests and alternatives
(those of the admitted stages), and none at the others. -/
local notation "Pairs" => ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt))

set_option maxHeartbeats 400000 in
/-- The page assignment read from a family of issues: the page and the physical issue of
the issue, where there is one. -/
def bookOf (pairs : Pairs) : Assignments m₀ ins columns ξc :=
  fun {_ _ _ hi _} Ce pts ν alt =>
    (pairs (hi := hi) Ce pts ν alt).map fun pr => (pr.page, pr.pair.toPhysicalIssue)

set_option maxHeartbeats 400000 in
/-- **The installation test of the issues**: the page assignment read from the issues,
and the trial test `trial` on the replayed day. -/
def checkedAssignment (pairs : Pairs) : PageTest m₀ ins ξc refs :=
  fun {_ _ _ _ _} Ce pts {_ _ _ _ _ _} bs rc ac =>
    checkAssignment m₀ ins columns ξc refs (bookOf m₀ ins columns ξc pairs) origin
      Ce pts bs rc ac ∧ trial Ce pts bs rc ac

variable (Inputs : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active},
      IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt) → Prop)

set_option maxHeartbeats 400000 in
/-- **The issues at the admitted stages.** At every admitted stage, packet, request and
alternative the family has an issue; its lists are registered at every reference of the
stage, and it satisfies the inputs `Inputs` of the replay. -/
def IssueAdmitted (pairs : Pairs) (j i : ℕ) : Prop :=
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
      ∃ pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt),
        pairs (hi := hi) Ce pts ν alt = some pr ∧
        (∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
          pr.Registered origin (refs.reference j i late ready)) ∧
        Inputs pr

set_option maxHeartbeats 400000 in
/-- **The replay of an issue at every length.** For every request and alternative and
every issue with the inputs `Inputs`, the bound and the prices are chosen before the
length. From some length on there is a day package of the issue that is controlled by
the bound, carries the invoice and passes the trial test. -/
def IssueReplay (j i : ℕ) : Prop :=
  ∀ w₀ G₁ (b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
    w₀.OnPacket (ins.books j) G₁ b → ins.Prepared j w₀ G₁ b →
    ∀ (hi : b.plan.threshold ≤ i), m₀.site.Ready q j i ∧ ins.InDiscs m₀.seed_discs.choose i →
    MarkedLimits.Accurate a.r q.D b.plan.watch i →
    ∀ (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val),
      let spread := seedSpreadFrames F b (ins.books j) (ins.pick j b.plan i hi P)
        (fun _ _ _ => ins.top i) (ins.top i) (fun _ _ _ => le_rfl) ξc
      let T := (spread.generic.table lifts).prescription
      ∀ j₀ (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active)
        (pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt)),
        Inputs pr →
        ∃ (d : BeforeLength (a.r.round.k i : ℝ))
          (prices : P.Label → Fare (a.r.round.k i : ℝ)),
          ∀ᶠ n in atTop, ∀ hn : rawStart b hi P T j₀ ≤ n,
            ∃ pk : IssuePackage m₀ ins columns ξc refs Ce pts pr T (z.δ / 100) n j₀,
              Controlled m₀ ins ξc refs Ce pts pk.bs pk.rc d ∧
              invoice Ce pts pk.bs pk.rc pk.ac hn d prices ∧ trial Ce pts pk.bs pk.rc pk.ac

set_option maxHeartbeats 400000 in
/-- The page check of a replayed day of a registered issue: the page of the issue,
read from the family, with the registration transported to the day's receipt. -/
theorem checkAssignment_of_registered (pairs : Pairs)
    (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))
    (hpr : pairs (hi := hi) Ce pts rq alt = some pr)
    (reg : ∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
      pr.Registered origin (refs.reference j i late ready))
    {Tp : Prescriptions (2 * f.π.a) a.d pl.plan.Active} {ηp : ℝ} {np jp : ℕ}
    (bs : IssuedBelts pl hi P Tp ηp Δ₁ ins.r₀ (TorusLevels.ruleCharge m₀.site.Q).value np jp
      rq alt)
    (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs)
    (same : pairPhysical m₀ ins ξc refs Ce pts bs rc ac = pr.pair) :
    checkAssignment m₀ ins columns ξc refs (bookOf m₀ ins columns ξc pairs) origin
      Ce pts bs rc ac := by
  obtain ⟨page, pair⟩ := pr
  subst same
  have r := reg rc.late.down rc.ready.down
  refine ⟨page, ?_, r.1, r.2.1, fun l m => ?_, fun l m => ?_⟩
  · show Option.map _ (pairs (hi := hi) Ce pts rq alt) = _
    rw [hpr]
    rfl
  · exact Eq.subst (motive := fun x => (refs.reference j i rc.late.down rc.ready.down).TableAt
      (v := bs.v) rc.sources (rc.registered.arc l x))
      ((rc.order.arc l).symm_apply_apply m) (r.2.2.1 l (rc.order.arc l m))
  · exact Eq.subst (motive := fun x => (refs.reference j i rc.late.down rc.ready.down).TableAt
      (v := bs.v) rc.sources (rc.registered.common l x))
      ((rc.order.common l).symm_apply_apply m) (r.2.2.2 l (rc.order.common l m))

set_option maxHeartbeats 400000 in
/-- **The H issue from the issues and their replay** (trchoice 371–425, trmark
298–332). Take a family of issues which has a registered issue with the inputs `Inputs`
at every admitted stage, and the replay of every issue with these inputs. Then `IssueAt`
holds for the page assignment read from the issues, with the physical issue of each
issue, and the installation test is the page assignment together with the trial test. -/
theorem issueAt_of_pairs (pairs : Pairs) {j i : ℕ}
    (admitted : IssueAdmitted m₀ ins columns ξc refs origin Inputs pairs j i)
    (replay : IssueReplay m₀ ins columns ξc refs lifts invoice trial Inputs j i) :
    IssueAt m₀ ins ξc refs lifts (checkedAssignment m₀ ins columns ξc refs origin trial pairs)
      invoice j i := by
  intro w₀ G₁ b packet prepared hi stage accurate P Ce pts spread T
  choose pr hpr reg inp using admitted w₀ G₁ b packet prepared hi stage accurate P Ce pts
  refine ⟨fun ν alt => (pr ν alt).pair.toPhysicalIssue, fun j₀ ν alt => ?_⟩
  obtain ⟨d, prices, tail⟩ :=
    replay w₀ G₁ b packet prepared hi stage accurate P Ce pts j₀ ν alt (pr ν alt) (inp ν alt)
  refine ⟨d, prices, tail.mono fun n day hn => ?_⟩
  obtain ⟨pk, ctrl, bill, tri⟩ := day hn
  exact ⟨pk.bs, pk.rc, pk.ac,
    ⟨checkAssignment_of_registered (pairs := pairs) (pr := pr ν alt) (hpr := hpr ν alt)
      (reg := reg ν alt) (bs := pk.bs) (rc := pk.rc) (ac := pk.ac) (same := pk.same) ..,
      tri⟩,
    congrArg PhysicalPair.toPhysicalIssue pk.same, ctrl, bill⟩

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
