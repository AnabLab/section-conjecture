import SectionConjecture.LogBound.TorusSelection.StagePlan
import SectionConjecture.LogBound.SeedEstimates.TourWord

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

section
open SeedEstimates SeedEstimates.GeneratingLine SeedEstimates.ArchSlice.Wire
open SeedEstimates.ArchSlice.Wire.ReferenceFeet

variable {N : ℕ} {L : Type} [Field L] [Algebra K L] {B : Centre U N K L}
  {I : Type} [Fintype I] [DecidableEq I] {O : VariationTuple}
  {V : TensorPresentation O I} {Q : CodeSeed σ B.spreadChart V}
  {n det : ℕ} (d : Q.Display e n det) {S : SeedBase B σ} {A : S.Tables e} {t : S.Seed}

/-- The equivalence of the original stops with the recorded vertex set. -/
def CodeSeed.Display.indexAt (h : d.atSeed A t) : Vertex I d.u.tour.m ≃ A.J t :=
  h.2.1.choose

variable (Y : SeedInput B ε) (H : Horizontal B) (κ : Type) [Finite κ]

set_option quotPrecheck false in
local notation "joint₀" => (Y.join (A.pinned ε)).withDesks H κ

/-- A pinned composite is the third summand of the full input. -/
def CodeSeed.Display.visitAt (h : d.atSeed A t) :
    Vertex I d.u.tour.m →
      Routes.Vertex ((joint₀).E (.inr (.inr t))) ((joint₀).A (.inr (.inr t)))
        ((joint₀).depth (.inr (.inr t))) :=
  fun j => Sum.inl (d.indexAt h j)

/-- Read one excursion order in the full input before any specialization. -/
def CodeSeed.Display.visitsWord (h : d.atSeed A t) (i : (joint₀).Seed) {l : ℕ}
    (pr : Fin (l + 1) → Routes.Vertex ((joint₀).E i) ((joint₀).A i) ((joint₀).depth i)) : Prop :=
  ∃ o : ExcursionOrder (fun _ : I => d.u.tour.m + 2) l,
    ∀ j, (⟨i, pr j⟩ : Σ y, Routes.Vertex ((joint₀).E y) ((joint₀).A y) ((joint₀).depth y)) =
      ⟨.inr (.inr t), d.visitAt Y H κ h (word o j)⟩

end

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk K₀ → Prop}
  {d : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  [CharZero K] [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]
namespace StagePlan

variable {a : StageAt e}
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (D : StagePlan σ ε (d := d) (Bt := Bt) (U := U) (K := K) a n)

open SeedEstimates SeedEstimates.ArchSlice.Wire SeedEstimates.ArchSlice.Wire.ReferenceFeet
open HodgeBounds

/-- The original plan and code index the composite on the descent. -/
abbrev Λ := DisplayCode D.s

/-- The input of this code fixes the indices of its tensor presentation. -/
abbrev I (t : D.Λ) := ((D.s t.1).plan.tree.input t.2).2.n.α

/-- The displayed frame on the actual tower of the stage. -/
abbrev G₀ (t : D.Λ) := D.table.G₀ t

/-- The one permutation supplied by the plan, before the window
family and before the choice of a joint point. -/
def displayIndex (t : D.Λ) :=
  (D.G₀ t).indexAt (A := D.T) (t := t) (D.table.matched.down t)

abbrev CompositeVertex (t : D.Λ) :=
  Routes.Vertex (D.input.E (.inr (.inr t))) (D.input.A (.inr (.inr t)))
    (D.input.depth (.inr (.inr t)))

set_option quotPrecheck false in
local notation "desks₁" => D.ι ⊕ ((D.s D.jH).plan.Node ⊕ Unit)

/-- Every visit is to a fixed vertex of the composite on this cover. -/
def compositeFoot (t : D.Λ) :=
  (D.G₀ t).visitAt D.slots D.horizontal (desks₁) (A := D.T) (t := t) (D.table.matched.down t)

/-- Record the original seed and all visits without depending on a choice
of marked realization. The consumer supplies the projections of the
same issued source on both sides of the comparison. -/
def Spells (t : D.Λ) :=
  (D.G₀ t).visitsWord D.slots D.horizontal (desks₁) (A := D.T) (t := t) (D.table.matched.down t)

end StagePlan
end
end SectionConjecture.LogBound.TorusSelection.Coverage
