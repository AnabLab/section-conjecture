import SectionConjecture.LogBound.TorusSelection.StagePlan
import SectionConjecture.LogBound.TraceCharts.FullDisplay

/-! # The displayed word at its original address -/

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
open HodgeBounds.DiagramBounds HodgeState Schanuel Presentation Circuit Seating Arena
open scoped Grid

/-- The original plan and code index the composite on the descent. -/
abbrev Λ := DisplayCode D.s

/-- The input of this code fixes the indices of its tensor presentation. -/
abbrev I (t : D.Λ) := ((D.s t.1).plan.tree.input t.2).2.n.α

/-- Use the displayed line of the actual tower and its comparison. -/
abbrev D₀ (t : D.Λ) := atDisplay D.table.towers.plans D.table.towers.cmp t

abbrev G₀ (t : D.Λ) := D.table.G₀ t

/-- The one permutation supplied by the plan, before the window
family and before the choice of a joint point. -/
noncomputable def displayIndex (t : D.Λ) :
    Vertex (D.I t) (D.G₀ t).u.tour.m ≃ D.T.J t :=
  (D.table.matched.down t).2.1.choose

abbrev CompositeVertex (t : D.Λ) :=
  Routes.Vertex (D.input.E (.inr (.inr t))) (D.input.A (.inr (.inr t)))
    (D.input.depth (.inr (.inr t)))

/-- Every visit is to a fixed vertex of the composite on this cover. -/
def compositeFoot (t : D.Λ) (j : Vertex (D.I t) (D.G₀ t).u.tour.m) :
    D.CompositeVertex t :=
  .inl (D.displayIndex t j)

variable {D} {r : D.input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ}
    (R : D.systems.Realization r)

variable {R} {levels : D.input.Seed → ℕ} {band : Transport.TensorBand}

/-- A word has the same named vertex at every occurrence, including
the two visits to the cusp and all intermediate returns. The order can
depend on the allotted number of steps. -/
def Spells (t : D.Λ) (x : R.lines.BeltSource R.frames levels 1 band) : Prop :=
  ∃ o : ExcursionOrder (fun _ : D.I t => (D.G₀ t).u.tour.m + 2) x.l,
    ∀ j, (⟨x.i, x.pr j⟩ : Σ y, Routes.Vertex (D.input.E y) (D.input.A y) (D.input.depth y)) =
      ⟨.inr (.inr t), D.compositeFoot t (word o j)⟩

theorem Spells.zero {t : D.Λ} {x : R.lines.BeltSource R.frames levels 1 band}
    (h : Spells (R := R) t x) :
    (⟨x.i, x.pr 0⟩ : Σ y, Routes.Vertex (D.input.E y) (D.input.A y) (D.input.depth y)) =
      ⟨.inr (.inr t), D.compositeFoot t cusp⟩ := by
  obtain ⟨o, visits⟩ := h
  simpa only [word_start] using visits 0

end StagePlan
end
end SectionConjecture.LogBound.TorusSelection.Coverage
