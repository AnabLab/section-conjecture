import SectionConjecture.LogBound.PriceChange.ChartBudget

/-!
# Moving table entries before choosing a thermal sample

Trsync 35–49 and trwindow 209–221. Fix the moving preparation and
its chart on the arithmetic registers. At each replica and day
collect the prescribed gates and pay for both matrices over a
field covering the routes and the substituted series.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Puiseux
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open FullRows LeafPlacement LeafGates
open scoped Grid Alphabet Classical

local instance arithmeticMovingSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)]
    {k J ε : ℝ} {Y : Type} {F : Type} [Field F] [NumberField F]

namespace Moving

variable (v : Moving ι k J ε) (η : ℝ) (ψ : ∀ j, (v.r j).A ↪ Y)
    (q : v.Chart Y) (φ : F →+* qbar) (n i : ℕ)

local notation "K₀" => counter k (melodies k η) n

/-- The shared allowance for a replica and a day in the chart variables. -/
def chartBudget : GrowthBudget F q.e :=
  q.budget (fun j => (v.r j).wireBudget φ (TensorBand.tone k η n i)) v.prep.pile

/-- The shot on each actual arithmetic page, preserving passive coordinates. -/
def chartTags : Tags K₀ i (v.p.inputsOf ι) (Puiseux Y qbar) :=
  fun j => renameGate (ψ j) ((v.r j).full (TensorBand.span n) i (TensorBand.tone k η n i))

/-- A full unit over the shared variables, for any expression on the page. -/
def fullUnit {X : Type} [PeriodBounds.Alphabet X] {p : Pile}
    (x : SeedLeaf (v.p.inputsOf ι) X p) : Air Y qbar ((K₀).table X p i) :=
  collect K₀ i (v.chartTags η ψ n i) x

/-- The moving input to the paired units in the preassigned slot order. -/
def chartUnits {m : Menu} (hm : v.prep.meal.menu = m) (l : Slot (layout m)) :
    Air Y qbar ((K₀).table (v.Y × v.prep.W) v.prep.pile i) :=
  v.fullUnit η q.wire n i (atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l)

/-- Coefficient descent is valid simultaneously for all slots.
Neither the certificate nor the units require the analytic slice. -/
theorem chart_stored [Fintype Y] (cover : ↑v.routeTest ⊆ Set.range φ)
    (inputs : ∀ j, (v.r j).InputsOver φ) {m : Menu} (hm : v.prep.meal.menu = m) :
    ∀ l, Stored φ (v.chartBudget η q φ n i)
      (upU (RingHom.id qbar) (v.chartUnits η q n i hm l)) := by
  let s := fun j => (v.r j).wireBudget φ (TensorBand.tone k η n i)
  have hs (j) : Stored φ (q.renamed s j) (v.chartTags η q.wire n i j) :=
    ((v.r j).full_stored φ (fun _ h => cover (v.routeTest_subset j h)) (inputs j)
      (TensorBand.span n) i (TensorBand.tone k η n i)).rename (q.wire j) (q.orders j)
  intro l
  let x := atSlot v.prep.meal (LeafTemplates.same v.prep.meal hm) l
  exact ((collect_stored (q.renamed s) K₀ i (v.chartTags η q.wire n i) x hs).up
    (collectBudget_le _ x (fun j => Finset.le_sup (f := q.renamed s) (Finset.mem_univ j)))).upU_id

end Moving

namespace Paired

variable [OriginalSpaceLaws] {η e H : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {M : ℕ}
    (v : ArchSlice.Paired a ι I w η J ε e H M)
    (q : v.moving.Chart Y) (φ : F →+* qbar) (n i : ℕ)

/-- The budget used by the physical chart is the preassigned one. -/
theorem chartBudget_eq :
    v.chartBudget q φ n i = v.moving.chartBudget η q φ n i := rfl

/-- Specialization of an individual leaf at any sample. -/
theorem fullUnit_eq (ψ : ∀ j, (v.moving.r j).A ↪ Y) {X : Type} [PeriodBounds.Alphabet X]
    {p : Pile} (x : SeedLeaf (v.moving.p.inputsOf ι) X p) :
    v.fullUnit ψ n i x = v.moving.fullUnit η ψ n i x := rfl

/-- The entire moving argument of the compiled paired units. -/
theorem chartUnits_inputs {m : Menu} (hm : v.moving.prep.meal.menu = m) :
    (fun l => v.fullUnit q.wire n i
      (atSlot v.moving.prep.meal (LeafTemplates.same v.moving.prep.meal hm) l)) =
        v.moving.chartUnits η q n i hm := rfl

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
