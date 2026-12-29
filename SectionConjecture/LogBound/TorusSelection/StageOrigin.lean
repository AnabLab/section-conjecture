import SectionConjecture.LogBound.TorusSelection.AtOpening

/-!
# Origin of the page at a packet stage

Use exactly the level and common order of the issued rows. Both
addresses refer to the same code, one on the horizontal part of the
cover and the other at the cusp of its displayed composite.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Clarity.holds

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] {ε : ℝ} {σ : k →+* ℂ}

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]
namespace StagePlan

variable {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)

open SeedEstimates SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet
open HodgeBounds HodgeBounds.DiagramBounds HodgeState Schanuel Presentation Circuit Seating Arena
open scoped Grid

open Horizontal.Sources SeedEstimates.CircleSeed.GeometricTree.Ordinary.DisplayColumns
open SeedEstimates.ArchSlice SeedLines
open OAI.Analysis.Harmonic
open scoped Alphabet
attribute [local instance] beltGateSky

variable {D} {r : D.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
    (R : D.systems.Realization r)
    [Fintype D.input.Seed]
    [∀ t, Fintype (Routes.Vertex (D.input.E t) (D.input.A t) (D.input.depth t))]
    [∀ t, DecidableEq (Routes.Vertex (D.input.E t) (D.input.A t) (D.input.depth t))]
    [Nontrivial (r.P.Cover D.B.ring)]

open SeedEstimates PricePlan OperandLetters PriceChange TourFormats.ScalarBills
open CatalogueLevels.PhysicalLayer CostedLists

variable {u : RegisterAt a} [NumberField f.π.F] [Algebra f.π.F ℂ]
  {z : LocalAt u} {q : WorkingAt z} {v : BudgetAt z} {st : SourceTerms}
  {tf : ScalarFormats} {cert : PriceCert v st tf}
  (ins : PriceInputs q cert)

set_option maxHeartbeats 400000 in
/-- The concrete origin test used for both lists of an unwindowed pair.
Every later check uses the same order, request and alternative. -/
def originFor (addr : (D.s D.jH).plan.tree.Code → D.Λ)
    (hot : (D.s D.jH).plan.tree.Code → (D.s D.jH).plan.Node) :
    HReading.PageOrigin (F := R.family) ins D.cH :=
  fun {i} p₀ page {_M} [_] {_ι} [_] {_κ _J _eps} v₀ src =>
    letI : DecidableEq D.input.Seed := Classical.typeDecidableEq _
    page.band = u.band ∧ page.scale = (a.r.round.k i).sqrt ∧
    FromPlan R p₀ page addr hot v₀ src

end StagePlan
end
end SectionConjecture.LogBound.TorusSelection.Coverage
