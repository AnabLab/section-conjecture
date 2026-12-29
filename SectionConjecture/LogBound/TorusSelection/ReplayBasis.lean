import SectionConjecture.LogBound.TorusSelection.ReplayStamp
import SectionConjecture.LogBound.InitialMotions.ReplayArc

/-!
# Match an issue with its prescribed reference and table

The reference coordinates, schedule and fee label are given before
choosing a replay. The book records the resulting stamp unchanged.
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


open Coding.SmallColumns.Table TorusLevels.PreparedPlan.DirectCommon.IssuedBelts

set_option genInjectivity false in
set_option genSizeOfSpec false in
set_option maxHeartbeats 400000 in
/-- The actual reference in its two input alphabets, and the table
at each original arc ordinal. All ordinals of a label use the same
invoice and all labels use the same extra count. -/
structure IssuePair.ReplayBasis where
  Z : Type
  [alphabet : PeriodBounds.Alphabet Z]
  [group : AddCommGroup Z]
  axes : Z ≃ pr.pair.moving.Y × pr.pair.scalar.Y
  ray : FlagMetric.RayCharts Z
  depth : ray.depth = 1
  extra : ℕ
  terms : P.Label → LabelTerms
  arc : ∀ lab : P.Label, Fin (ordA lab).marks →
    ReplayArc (a.r.round.k i) (pr.pair.list lab).depth
      ((pr.pair.list lab).order RoleSlots.time) (pr.pair.list lab).φ
      (fun j₀ n => scalarPage pr.pair.scalar (j₀ + 3) n) extra (terms lab)

attribute [instance] IssuePair.ReplayBasis.alphabet IssuePair.ReplayBasis.group

variable {pr} (basis : pr.ReplayBasis)

set_option maxHeartbeats 400000 in
/-- The entry of the book before the replica, with every step supplied
by the table on this same ordered list. -/
def IssuePair.ReplayBasis.stamp : pr.ReplayStamp where
  Z := basis.Z
  axes := basis.axes
  ray := basis.ray
  depth := basis.depth
  extra := basis.extra
  steps j₀ n lab h := (basis.arc lab h).steps orders₁ j₀ n

set_option maxHeartbeats 400000 in
/-- The stamp and the label terms come from the prescribed data.
This predicate is independent of the lookup in the book. -/
def IssuePair.ReplayStamp.geometric (stamp : pr.ReplayStamp)
    (extra : ℕ) (t : P.Label → LabelTerms) : Prop :=
  stamp = basis.stamp ∧ stamp.extra = extra ∧ basis.terms = t

end
end HReading
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
