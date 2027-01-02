import SectionConjecture.LogBound.TraceCharts.FullDisplay
import SectionConjecture.LogBound.TorusSelection.StageWord
import SectionConjecture.LogBound.TorusSelection.PageReference
import SectionConjecture.LogBound.TraceCharts.OpeningAt
import SectionConjecture.LogBound.TorusSelection.PageAssignment

/-! # Installed reference on the displayed plan at one stage -/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)

open Matrix Polynomial ArchSlice.Wire.ReferenceFeet
local instance stageDisplayedDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Algebra.IsAlgebraic ℚ k]

variable {a} {e : Setup l} {n det : ℕ}

/-- The exact frame of a display for one choice of price windows. -/
def Display.HasCover (d : a.Display e n det) {Ω : Type 1} (Q : Ω) : Prop :=
  ∃ (Tag : Type) (W : Tag → Set (a.hallAt d.M d.fibre).Pt),
    HEq Q (d.frame.cover d.cov W)

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage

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
    [Fintype D.input.Seed] [DecidableEq D.input.Seed]
    [∀ t, Fintype (Routes.Vertex (D.input.E t) (D.input.A t) (D.input.depth t))]
    [∀ t, DecidableEq (Routes.Vertex (D.input.E t) (D.input.A t) (D.input.depth t))]
    [Nontrivial (r.P.Cover D.B.ring)]
    {levels : D.input.Seed → ℕ} {e₀ : ℕ+}
    {he₀ : ∀ t, Nat.card (GL (R.frames t).I (ZMod (2 ^ levels t))) ∣ e₀.val}
    (p₀ : R.lines.RegisteredFrames R.frames levels e₀ he₀)
    (page : AssignedPage D.cH)

set_option quotPrecheck false in
local notation "plan₀" => LivePlan.plan (D.s D.jH)
set_option quotPrecheck false in
local notation "codes" => OrdinaryTree.Code (Plan.tree (plan₀))
set_option quotPrecheck false in
local notation "region₀" => page.band.preimage page.scale

variable (addr : (codes) → D.Λ)
    (hot : (codes) → (plan₀).Node)

set_option maxHeartbeats 400000 in
/-- Use the two ends of the opening on the same ticket as every
registered edge. The stage addresses are the displayed codes, with the
hot vertex in the plan and the cusp of the composite in the joint graph. -/
def AtOpening
    (rp : PageReference (a := D.cH) (A := D.sources) (E := D.placement)
        (Y := D.slotSystems.join (D.T.systems ε)) (R := R) p₀ page) (c : codes) : Prop :=
  let t := addr c
  let left := rp.seats.vertex (.inl (hot c))
  let right := D.compositeFoot t cusp
  ∃ (d₀ : R.lines.DisplayedHot R.frames levels e₀ he₀ left
        ⟨.inr (.inr t), right⟩ (region₀).len)
    (op : HotOpening d₀),
      p₀.OpensAt rp.σ₀ rp.hσ (rp.dock left)
        ((plan₀).openingAt (region₀) page.raw.frames c) op ∧
      (D.G₀ t).HasCover d₀.Fc ∧
      ∃ order : ExcursionOrder (fun _ : D.I t => (D.G₀ t).u.tour.m + 2) d₀.length,
        HEq d₀.tp.pos order.pos ∧ ∀ j, d₀.pr j = D.compositeFoot t (word order j)

set_option maxHeartbeats 400000 in
/-- Test the assigned page on the plan. The band and opening belong
to the same grade. Each written visit follows the displayed tour of its
selected source. Repeating an occurrence keeps the code of its block. -/
def FromPlan {M : Type} [Fintype M] {ι : M → Type} [∀ j, Finite (ι j)]
    {κ J₀ ε₁ : ℝ} (v : Moving ι κ J₀ ε₁)
    (src : ∀ t, R.lines.BeltSource R.frames levels 1 (SeedEstimates.band ι v.p t)) : Prop :=
  ∃ rp : PageReference (a := D.cH) (A := D.sources) (E := D.placement)
        (Y := D.slotSystems.join (D.T.systems ε)) (R := R) p₀ page,
    (∀ c, AtOpening R p₀ page addr hot rp c) ∧
    ∃ code : M → (codes),
      (∀ c, ∃ b, code b = c ∧ HEq b (page.seats c).block) ∧
      ∀ z, D.Spells (addr (code z.1)) (src z).i (src z).pr

end StagePlan
end
end SectionConjecture.LogBound.TorusSelection.Coverage
