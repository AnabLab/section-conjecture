import SectionConjecture.LogBound.TorusSelection.ReplayStage
import SectionConjecture.LogBound.TorusSelection.ReplayStamp

/-!
# Estimates on the one pair chosen at each request

Construct the pages and the physical lists before choosing a replica.
The geometric bounds, replay and payments refer to the same list at
each label. The arithmetic test stays in the page read by the banks.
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


open IssuedBelts
variable (lifts : ℕ+)
variable (origin : PageOrigin (F := F) ins columns)

variable (geom : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active},
      ∀ (pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt)),
        pr.ReplayStamp → (P.Label → LabelTerms) → Prop)

set_option maxHeartbeats 400000 in
/-- An issue carries its schedule on the unwindowed lists, fixed
before the replica, label positions or terminal windows. -/
def selectedBook : ReplayBook m₀ ins columns ξc := by
  classical
  intro j b i hi P Ce pts ν alt
  let good := fun item : Σ pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi)
      Ce pts (rq := ν) (alt := alt), pr.ReplayStamp =>
    (∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
      item.1.Registered origin (refs.reference j i late ready)) ∧
    item.1.Inputs refs (item.1.jointGeometry (fun extra terms =>
      item.2.extra = extra ∧ geom item.1 item.2 terms))
  exact if h : ∃ item, good item then some h.choose else none

section

variable {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active}

set_option maxHeartbeats 400000 in
/-- A successful lookup in the original book recovers both the
registration at every reference of this stage and the inputs used
to quote this very stamp. -/
theorem selected_spec
    {item : Σ pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi)
        Ce pts (rq := ν) (alt := alt), pr.ReplayStamp}
    (read : selectedBook m₀ ins columns ξc refs origin geom (hi := hi) Ce pts ν alt = some item) :
    (∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
      item.1.Registered origin (refs.reference j i late ready)) ∧
    item.1.Inputs refs (item.1.jointGeometry (fun extra terms =>
      item.2.extra = extra ∧ geom item.1 item.2 terms)) := by
  classical
  unfold selectedBook at read
  split at read
  · rename_i existsItem
    cases Option.some.inj read
    exact existsItem.choose_spec
  · contradiction

end

variable (book : ReplayBook m₀ ins columns ξc)

set_option maxHeartbeats 400000 in
/-- The replay at an arbitrary length can only use the stamp attached
to this very pair in the selected book. -/
def issuedPieces : ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      {Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl}
      {pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val}
      {ν : Request (2 * f.π.a) a.d} {alt : b.plan.Active},
      IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt) → ℕ →
      (P.Label → LabelTerms) → Prop :=
  fun {_ _ _ hi _ Ce pts ν alt} pr extra terms =>
    ∃ stamp : pr.ReplayStamp, book (hi := hi) Ce pts ν alt = some ⟨pr, stamp⟩ ∧
      stamp.extra = extra ∧ geom pr stamp terms

set_option maxHeartbeats 400000 in
/-- Check the assigned page and both original lists using the very
entry whose digits and terminal units are tested on this receipt. -/
def bookPage : PageTest m₀ ins ξc refs :=
  checkedAssignment m₀ ins columns ξc refs origin
    (installedReplay m₀ ins columns ξc refs book) (replayPairs m₀ ins columns ξc book)

set_option maxHeartbeats 400000 in
/-- The geometric producer supplies one unwindowed issue with its stamp
at each admitted packet and alternative. This is before the choice of
any terminal calendar. -/
def CanIssue (j i : ℕ) : Prop :=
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
      ∃ item : Σ pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi)
          Ce pts (rq := ν) (alt := alt), pr.ReplayStamp,
        (∀ (late : refs.start j ≤ i) (ready : m₀.site.Ready q j i),
          item.1.Registered origin (refs.reference j i late ready)) ∧
        item.1.Inputs refs (item.1.jointGeometry (fun extra terms =>
          item.2.extra = extra ∧ geom item.1 item.2 terms))

set_option maxHeartbeats 400000 in
/-- Admission of the book chosen at each packet, retaining the actual
stamp on the issue in the last geometric condition. -/
theorem selected_admitted {j i : ℕ}
    (admit : CanIssue m₀ ins columns ξc refs origin geom j i) :
    let chosen := selectedBook m₀ ins columns ξc refs origin geom
    IssueAdmitted m₀ ins columns ξc refs origin
      (fun pr => pr.Inputs refs (pr.jointGeometry (issuedPieces m₀ ins columns ξc geom chosen pr)))
      (replayPairs m₀ ins columns ξc chosen) j i := by
  intro chosen w₀ G₁ b packet prepared hi active accurate P Ce pts ν alt
  have existsItem := admit w₀ G₁ b packet prepared hi active accurate P Ce pts ν alt
  let item := existsItem.choose
  have eq : chosen (hi := hi) Ce pts ν alt = some item := by
    classical
    exact dif_pos existsItem
  refine ⟨item.1, ?_, existsItem.choose_spec.1, ?_⟩
  · exact congrArg (Option.map Sigma.fst) eq
  refine existsItem.choose_spec.2.elim fun late h => h.elim fun ready data => ?_
  obtain ⟨rows, left, right, leftLine, rightLine, start, positions, length, jets, limits,
    extra, prices, cost, size, schedule⟩ := data
  exact ⟨late, ready, rows, left, right, leftLine, rightLine, start, positions, length, jets,
    limits, extra, prices, cost, item.2, eq, size, schedule⟩

set_option maxHeartbeats 400000 in
/-- Replay the assigned issue for each alternative and use the same
installed trial for the numerical payment. -/
theorem book_offers
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away r.P.d) (r.P.Cover Bᵣ.ring))
    (admitted : ∀ j, ∀ᶠ i in atTop, IssueAdmitted m₀ ins columns ξc refs origin
      (fun pr => pr.Inputs refs (pr.jointGeometry (issuedPieces m₀ ins columns ξc geom book pr)))
      (replayPairs m₀ ins columns ξc book) j i)
    (supply : ∀ j, ∀ᶠ i in atTop, ReplayPrices m₀ ins columns ξc refs lifts
      (installedReplay m₀ ins columns ξc refs book) (issuedPieces m₀ ins columns ξc geom book) j i)
    (paid : ∀ j, ∀ᶠ i in atTop, PaymentAt m₀ ins ξc refs lifts
      (bookPage m₀ ins columns ξc refs origin book) (invoiceAt m₀ ins ξc refs) j i) :
    ∀ j, ∀ᶠ i in atTop, OffersAt m₀ ins ξc refs lifts
      (bookPage m₀ ins columns ξc refs origin book) j i := by
  refine offers_on_tail m₀ ins ξc refs lifts _ (invoiceAt m₀ ins ξc refs) ?_ paid
  intro j
  exact ((admitted j).and (supply j)).mono fun _ h =>
    issueAt_of_prices m₀ ins columns ξc refs lifts
      (installedReplay m₀ ins columns ξc refs book) (issuedPieces m₀ ins columns ξc geom book)
      origin (replayPairs m₀ ins columns ξc book) hlifts h.1 h.2

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
