import SectionConjecture.LogBound.TorusSelection.LiveMenu
import SectionConjecture.LogBound.TorusExpansion.ArcConvergence
import SectionConjecture.LogBound.SeedEstimates.PreparedColumns

/-!
# Read the numerical bounds on the chosen model

Trperiod 800–848 and trchoice 348–425. Use the exponent on the
interpolation itself, all the inverse radii and the losses of the
fixed horizontal presentations. No label, lift or phase is sampled
in these choices.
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

/-- Bounds from the finite schedule and the compact sets of the
fixed templates. `order` includes any lower order required by a
wire. The initial scalar tour has one edge on each side of the
interior stops. A route with `l` edges costs `2*l+1` in circuit
length and needs cutback at least `1+l+1+8`. -/
structure ScheduleBounds where
  edges : ℕ
  jets : ℕ
  order : ℕ
  origin : ℝ
  format : ℕ → ℝ
  terminal : ℕ → ℝ
  receiver : ℕ → ℝ
  band : ℕ → ℝ
  scalarWeight : ℕ
  scalarRadius : ℝ

namespace ModelCert

variable (M : ModelCert r C Ls F Menus C₀ q)
    (b₀ : ScheduleBounds) {ι : Type} [Finite ι] (num den : ι → ℕ)

/-- The `num` and `den` here are the fixed `m` and `n` of
`DisplayColumns`, including the singleton horizontal sources. -/
def menuBounds : MenuBounds where
  length := 2 * b₀.edges + 1
  jets := b₀.jets
  coeff := M.site.ord
  expansion := Real.log (Fintype.card M.site.S.b.J) + (M.site.A.growth + 1) + 1
  origin := max b₀.origin (∑ t, M.site.pR t)
  depth := 1
  hd := one_pos
  format := b₀.format
  terminal := b₀.terminal
  receiver := b₀.receiver
  bottom := (precision_floor num den b₀.order).choose
  band := b₀.band
  cutback := 1 + b₀.edges + 1 + 8
  scalarWeight := b₀.scalarWeight
  scalarRadius := b₀.scalarRadius

/-- The common bottom covers the dyadic loss of every numerator and denominator pair. -/
theorem menu_precision (j : ι) :
    (↑(num j * den j) : ℤ_[2]).valuation ≤ (M.menuBounds b₀ num den).bottom.val :=
  (precision_floor num den b₀.order).choose_spec.2 j

/-- The sum reserved at the origin dominates the charge of each seed. -/
theorem menu_origin (i : ϑ) :
    M.site.pR i ≤ (M.menuBounds b₀ num den).origin :=
  (Finset.single_le_sum (f := M.site.pR) (fun j _ => M.site.hpR j)
    (Finset.mem_univ i)).trans (le_max_right _ _)

/-- Cover the complex rate of this very digit rule at its original order. -/
theorem menu_rate :
    TorusExpansion.complexRate M.site.Q M.site.A M.site.ord ≤
    Radial.archRate ⟨p, Fact.out⟩ (M.menuBounds b₀ num den).coeff
      (max 0 (M.menuBounds b₀ num den).expansion + M.site.Q.rule.D) := by
  unfold TorusExpansion.complexRate Radial.archRate
  apply add_le_add_left
  apply add_le_add_left
  refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
  simp only [menuBounds]
  exact le_of_eq (by ring)

variable {Z : Type} [Finite Z]
    {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d D : Subtype P} {N : CircleSeed.GeometricTree.Ordinary.Generators d}
    {B : CircleSeed.GeometricTree.Ordinary.Tests N}
    (plans : Z → LivePlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D)
    (stops : ∀ z c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (plans z).plan c))
    (which : Request (2 * f.π.a) a.d → Z × Z)

/-- Supply the three operands of the pricing rule by projecting
`menu`, `floor` and `probe` from this single choice. -/
def seedMenu : SeedMenu q :=
  SeedMenu.ofLive q plans stops (M.menuBounds b₀ num den) which

section Columns

variable {h a₀ r₀ : Z → ℕ}
    {s : Z → LivePlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D}
    {Y : ∀ i, Panel 2 D.1 (PeriodFlags.Ix (h i) (a₀ i) (r₀ i))}
    {G₀ : ∀ i, ModuleFlag K (PeriodFlags.Ix (h i) (a₀ i) (r₀ i))}
    {p₀ : ∀ i, CentralPlan (CircleSeed.GeometricTree.Ordinary.admissible d B.selection) D
      (Y i) (G₀ i) (s i)}
    (cols : ∀ i, DisplayColumns (p₀ i))
    (t : ∀ i c, StopColumn (CircleSeed.GeometricTree.Ordinary.Requests.frameAt (s i).plan c))

/-- Read the last cold vertex of each displayed plan. The input
tree still has the very same occurrences and hence the same towers.
Keep the parameters from the integral markings for the level bound. -/
def displayedMenu : SeedMenu q :=
  M.seedMenu b₀ (fun i => (cols i).m) (fun i => (cols i).n)
    (fun i => (cols i).cold.live) t which

/-- The menu preserves the recipe at the last cold vertex of this display. -/
theorem displayed_recipe (i : Z) :
    (M.displayedMenu b₀ which cols t).menu.frames.recipe i =
      (cols i).cold.live.plan.tree.recipe := rfl

/-- The issued bottom covers the dyadic loss of this display’s actual multipliers. -/
theorem displayed_precision (i : Z) :
    (↑((cols i).m * (cols i).n) : ℤ_[2]).valuation ≤
      (M.displayedMenu b₀ which cols t).menu.list.bottom.val :=
  M.menu_precision b₀ (fun i => (cols i).m) (fun i => (cols i).n) i

end Columns

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
