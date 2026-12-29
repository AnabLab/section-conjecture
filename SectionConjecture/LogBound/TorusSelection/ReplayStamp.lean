import SectionConjecture.LogBound.TorusSelection.IssuePair
import SectionConjecture.LogBound.PriceChange.ReplayDigits
import SectionConjecture.LogBound.PriceChange.ArcPieces

/-!
# Replay of the original H issue on the paid calendar

The choice at an original mark includes the reference coordinates
and the schedule on each register. A subsequent receipt must use both
physical lists, the designated leaf and that action on its own digits.
Trchoice 407–441 and trcal 449–468.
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
    {rq : Request (2 * f.π.a) a.d} {alt : pl.plan.Active}


open OperandCosts OperandSheets JointPlan Schanuel.ThermalPrice CostedLists
open PlacementMean RowLaws SignedSamples BoundaryCosts.Physical
open CAT Window HodgeBounds.DiagramBounds ShiftedLattice
open InternalSheets Circuit HodgeBounds.DiagramBounds
open Seating Arena SeedCompilation Adapter Construction Schanuel.ThermalPrice
open PeriodBounds Groups FullRows ScalarSteps TerminalBudget
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Pitch.Stock SurfaceEnergy.JetCost Flags FinitePanels Schanuel.Pairing
open LeafLinks LeafPlacement LeafTemplates LeafGates ArchOutput
open scoped Alphabet

attribute [local instance] PhysicalIssue.finiteB PhysicalIssue.finiteI
  ArcList.vars ArcList.field ArcList.number Run.fin Run.dec

section

variable {m₀ ins columns ξc Ce pts}
  (pr : IssuePair m₀ ins columns ξc (pl := pl) (hi := hi) Ce pts (rq := rq) (alt := alt))

set_option quotPrecheck false in
local notation "ordA" lab:max => marksLeft (pl := pl) (hi := hi) (rq := rq) (alt := alt)
  m₀ ins ξc Ce pts lab
set_option quotPrecheck false in
local notation "orders₁" => (pl.plan.modes P hi).orders

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The reference and the terminal lists of this packet. The stage
instantiates steps by the arc pieces of the actual table. They depend on
the replica and length, never on the port at which the array is read. -/
structure IssuePair.ReplayStamp where
  Z : Type
  [alphabet : PeriodBounds.Alphabet Z]
  [group : AddCommGroup Z]
  axes : Z ≃ pr.pair.moving.Y × pr.pair.scalar.Y
  ray : FlagMetric.RayCharts Z
  depth : ray.depth = 1
  extra : ℕ
  steps : ∀ (j₀ n : ℕ) (lab : P.Label), Fin (ordA lab).marks → Fin (extra + 1) →
    TerminalBudget.Piece (pr.pair.list lab).L (pr.pair.list lab).depth
      (Fin (Calendar.width orders₁ j₀ n) × scalarPage pr.pair.scalar (j₀ + 3) n)

attribute [instance] IssuePair.ReplayStamp.alphabet IssuePair.ReplayStamp.group

variable {pr} (stamp : pr.ReplayStamp)
  {T η n j₀} (bs : IssuedBelts pl hi P T η (Division.Slots e.Y e.Y f.π.a) ins.r₀
      (TorusLevels.ruleCharge m₀.site.Q).value n j₀ rq alt)
  (rc : Receipt m₀ ins ξc Ce pts bs refs) (ac : ArcActions m₀ ins bs)

set_option maxHeartbeats 400000 in
/-- Both original orders and the two calculations on the actual receipt.
The projection uses the inverse orders for the pages, charts, axes, slot
phases, tickets and reset. The last equality looks up the same inverse
ordinal before the reset in ac.last is applied. -/
def IssuePair.ReplayStamp.OnReceipt : Prop :=
  let entry := (ins.books j).entry rq (ins.pick j pl.plan i hi P rq alt) .H
  pairPhysical m₀ ins ξc refs Ce pts bs rc ac = pr.pair ∧
  bs.m₀ = j₀ + 3 ∧ bs.M = issuedModes orders₁ j₀ stamp.extra ∧
  (∃ (axes : stamp.Z ≃ bs.v.Y × bs.s₀.Y) (pick : bs.R₀),
    HEq axes stamp.axes ∧ HEq pick entry.pick ∧
    ReplayDigits bs.v bs.η bs.s₀ bs.hm bs.hm' axes stamp.ray z.t₀ pick bs.F₀ bs.D₀) ∧
  ∀ lab h, HEq (ac.units lab ((rc.order.arc lab).symm h))
    (TerminalBudget.Schedule.fromPieces orders₁ j₀ n (stamp.steps j₀ n lab h)).unit

end

set_option maxHeartbeats 400000 in
/-- The single family issued before the replica and its lengths. -/
abbrev ReplayBook :=
  ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (Σ pr : IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt),
        pr.ReplayStamp)

variable (book : ReplayBook m₀ ins columns ξc)

set_option maxHeartbeats 400000 in
/-- The family of issues consumed by the installation and admission checks. -/
def replayPairs :
    ∀ {j : ℕ} {b : PreparedPlan a.r q.E z.B q.t (q.w j) v.regime}
      {i : ℕ} {hi : b.plan.threshold ≤ i}
      {P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q}
      (Ce : ∀ l : P.Label, MarkedCentres.Centre P l q.Hl)
      (pts : SeedPoints Ls m₀.site.patch m₀.site.right m₀.site.Y a.r P Ce m₀.site.R₀'
        m₀.site.ε m₀.site.δ' F.frames (fun _ => 1) (fun _ => le_rfl)
        (SeedFrames.bottomProduct F.frames 1).val)
      (ν : Request (2 * f.π.a) a.d) (alt : b.plan.Active),
      Option (IssuePair m₀ ins columns ξc (pl := b) (hi := hi) Ce pts (rq := ν) (alt := alt)) :=
  fun {j b i hi P} Ce pts ν alt =>
    (book (j := j) (b := b) (i := i) (hi := hi) (P := P) Ce pts ν alt).map Sigma.fst

set_option maxHeartbeats 400000 in
/-- Trial parameter of checkedAssignment. Keep the stamp on the same
issue at every length, including the original receipt. -/
def installedReplay : PageTest m₀ ins ξc refs :=
  fun {_ _ _ hi _} Ce pts {_ _ _ _ ν alt} bs rc ac =>
    ∃ item, book (hi := hi) Ce pts ν alt = some item ∧
      item.2.OnReceipt refs bs rc ac

end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
