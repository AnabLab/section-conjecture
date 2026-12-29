import SectionConjecture.LogBound.TorusSelection.SeedBounds
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets

/-!
# The displayed ledger after choosing the price menu

Trmark 163–220 and trchoice 348–425. Pass from the display column
to the measured cover used for ticketing. The windows are enlarged
once and the two numerical capacities may be raised on this cover.
The seed name, the whole sequence of levels and the ordered marks
are those of the original display.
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
variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
attribute [local instance] ListTerms.finite ListTerms.tails

variable [Fintype ϑ] {q : WorkingAt z}

open OAI.AlgebraicGeometry.ZilberPink Schanuel Presentation CAT Circuit
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Construction
open scoped Grid Alphabet

open MarkedSystems PuiseuxBounds MarkedCharts Arith
open AffinePackets.Graph.Extensions TorusExpansion.Interpolation
open MovingGates VolumeComparison Puiseux Adapter
attribute [local instance] JointPlan.Centres.fibreFintype


open Availability FlagGeneration GeometricDetection FormalFlags
open CircleSeed.GeometricTree.Ordinary HodgeBounds.DiagramBounds Seating
attribute [local instance] Clarity.holds

variable [Tangent.Current]


namespace ModelCert

variable (M : ModelCert r C Ls F Menus C₀ q)
    (b₀ : ScheduleBounds) {Z : Type} [Finite Z]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d D : Subtype P} {N : CircleSeed.GeometricTree.Ordinary.Generators d}
    {B : CircleSeed.GeometricTree.Ordinary.Tests N}
    (which : Request (2 * f.π.a) a.d → Z × Z)
variable {h a₀ r₀ : Z → ℕ}
    {s : Z → LivePlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D}
    {Y : ∀ i, Panel 2 D.1 (PeriodFlags.Ix (h i) (a₀ i) (r₀ i))}
    {G₀ : ∀ i, ModuleFlag K (PeriodFlags.Ix (h i) (a₀ i) (r₀ i))}
    {p₀ : ∀ i, CentralPlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D
      (Y i) (G₀ i) (s i)}
    (cols : ∀ i, DisplayColumns (p₀ i))
    (t : ∀ i c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s i).plan c))


set_option maxHeartbeats 400000 in
/-- The threshold of the moving trace covers all excursions at the
selected live plans, including codes not used in the current bin. -/
theorem displayed_length (i : Z) (c : (s i).plan.tree.Code) :
    (t i c).length ≤ (M.displayedMenu b₀ which cols t).menu.list.length :=
  ((DeskFrames.lengths (fun i => (cols i).cold.live) t).choose_spec i c).trans
    (le_max_right _ _)

/-- These are the two fixed bounds used by the H trace at the
certificate's recipe. -/
theorem displayed_trace :
    2 * b₀.edges + 1 ≤ (M.displayedMenu b₀ which cols t).menu.list.length ∧
    max (max CuspRoute.firstJets Moving.firstJets) b₀.jets = (M.displayedMenu b₀ which cols t).menu.list.jets :=
  ⟨le_max_left _ _, rfl⟩

open MarkedCharts.HallFrames

set_option maxHeartbeats 400000 in
/-- Apply this to the ledger entry named by the comparison at the
display column. The resulting equation is the full equality needed
by the ticket table, at any raised capacities. -/
theorem displayed_ledger (i : Z) (c : (s i).plan.tree.Code)
    {entry : Σ J, SeedFrames J}
    (he : (⟨(t i c).cover.C.W, (t i c).cover.toSeedFrames⟩ : Σ J, SeedFrames J) = entry)
    {n det : ℕ} (large : ∀ b, (M.displayedMenu b₀ which cols t).menu.frames.N i b ≤ n ∧
      (M.displayedMenu b₀ which cols t).menu.frames.bound i b ≤ det)
    (V : ∀ j, Set ((M.displayedMenu b₀ which cols t).menu.frames.formats.T i j)) :
    let G := (M.displayedMenu b₀ which cols t).menu.frames.measured i large V c
    (⟨G.C.W, G.toSeedFrames⟩ : Σ J, SeedFrames J) = entry :=
  he

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
