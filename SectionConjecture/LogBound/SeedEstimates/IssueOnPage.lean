import SectionConjecture.LogBound.SeedEstimates.PlanGraph
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# Issue a pattern on the ordinary page

Trmark 298–318 and 372–378. A reset at a leaf has the hot block
first, followed by that occurrence's seed. Choose the pattern on
the resulting page with its original order of blocks.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5 OrdinaryTree LeafSeat
open scoped LaurentSeries Grid Alphabet

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}
    (p : Plan φ i X F) (K : Region)

local notation "index₀" => fun c : OrdinaryTree.Code (Plan.tree p) => Prod.fst (OrdinaryTree.input (Plan.tree p) c)
local notation "data₀" => fun c => pageWire (index₀ c) K
local notation "page₀" => SourceRecipe.stdWire K (data₀) (OrdinaryTree.recipe (Plan.tree p))

/-- The leaf matrices and the display change are in the nominated frames. -/
def Plan.pageGraph (reset : ∀ c, Matrix (index₀ c).α (index₀ c).α ℤ_[2])
    (w : GL i.α ℤ_[2]) : FiniteDiagram (page₀) (Band.regionWire K i) := by
  have inj : Function.Injective (copP K w.val) := by
    apply Function.LeftInverse.injective (g := copP K w⁻¹.val)
    intro z
    change ((copP K w⁻¹.val).comp (copP K w.val)) z = z
    rw [← Band.copP_mul, Units.inv_mul, Band.copP_one]
    rfl
  refine (p.graph K (data₀) id ?_).display (copP K w.val) inj
  intro c
  exact (FiniteDiagram.single (Band.regionWire K (index₀ c))).col
    (C := Band.regionWire K (index₀ c)) (copP K (reset c))

/-- One instruction before the choice of any observation, with the maps
that `M5.central_reading` must retain. -/
theorem Plan.issue_on_page (reset : ∀ c, Matrix (index₀ c).α (index₀ c).α ℤ_[2])
    (w : GL i.α ℤ_[2]) :
    ∃ (C : PairedData) (q : (page₀).W →+ C.W) (j : (Band.regionWire K i).W →+ C.W)
      (ψ : DigitWindows.Pattern (page₀).X (Band.regionWire K i).X),
      Function.Surjective q ∧ Function.Injective j ∧
        (∀ x y, (p.pageGraph K reset w).holds x y ↔ q x = j y) ∧
        IssuedCharts.Presents (page₀) (Band.regionWire K i) C q j ψ :=
  (p.pageGraph K reset w).issue

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
