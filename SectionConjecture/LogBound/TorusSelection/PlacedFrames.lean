import SectionConjecture.LogBound.TorusSelection.JointDesks

/-!
# Horizontal factors with any given frames

Trmark 188–211 and 299–318 (#2120, the H certificate). Every distinct middle
object of the generating diagram, and the hot tensor domain at the home of an
occurrence, keeps a frame of its own on the joint graph (oai-miner, design A).
A placement of the auxiliary line accepts any frames of its desk, not only those
of an arithmetic marking. Adjoin the new middle systems to the original horizontal
systems before translation, on the same placement; the plans are needed only on
the original summand.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree.Ordinary LevelTorsors

attribute [local instance] Clarity.holds

namespace Horizontal.Placement

variable {H : Horizontal B} {J : Hall} (E : H.Placement J)

/-- The desk of a placement with any given frames on its Hall. The projection is
the one of `marked`; only the frames are free. -/
def withFrames (F : SeedFrames J) : H.Desk where
  D := J
  C := E.C
  ψ := E.ψ
  line_eq := E.line_eq
  const := E.const
  h := DeskProjection.projection E.C
  projection := DeskProjection.projection_hom E.C
  F := F

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem withFrames_F (F : SeedFrames J) : (E.withFrames F).F = F := rfl

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The desk of an arithmetic marking is the desk with the frames of its integral
system. -/
theorem marked_eq_withFrames [Tangent.Current] {K₀ : IntermediateField ℚ ℂ}
    {P : MarkedSystems.Desk K₀ → Prop} {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d r₀ : ℕ} {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)}
    {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)} {plan : CentralPlan ok D Z F s}
    (a : plan.ArithmeticMarking) (E : H.Placement D.1) :
    E.marked a = E.withFrames (SeedFrames.ofIntegral a.integral) := rfl

end Horizontal.Placement

namespace Horizontal.Sources

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  (Fm : μ → SeedFrames D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)

/-- The original horizontal systems, then the new middle systems, all on the same
placement. -/
def desksWith : ι ⊕ μ → H.Desk :=
  Sum.elim (fun t => E.marked (A.a t)) (fun m => E.withFrames (Fm m))

/-- Install the original lattices and the frames of the middle systems at once,
before translation. -/
def systemsWith : SeedSystems (S.withDesks H (ι ⊕ μ)) H.emb :=
  Desk.adjoinAll (A.desksWith E Fm) Y

variable {r : (S.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (A.systemsWith E Fm Y).Realization r)

/-- The single-system comparison of an original horizontal system uses its actual
factor of the joint graph. -/
def atSourceWith (t : ι) :
    ((E.marked (A.a t)).adjoin Y).Realization (SeedInput.focus (.inl t) r) :=
  Desk.focus (A.desksWith E Fm) Y R (.inl t)

omit [Algebra.IsAlgebraic ℚ k] in
/-- On the original summand, the input of the plan is the level of the joint graph. -/
theorem input_levelWith (t : ι) (j : ℕ) :
    (E.pair (A.a t) Y (A.atSourceWith E Fm Y R t) j).U = (R.frames (.inl (.inl t))).level j :=
  rfl

/-- The factor of a middle system, read alone on the joint graph. -/
def atMiddle (q : μ) :
    ((E.withFrames (Fm q)).adjoin Y).Realization (SeedInput.focus (.inr q) r) :=
  Desk.focus (A.desksWith E Fm) Y R (.inr q)

omit [Algebra.IsAlgebraic ℚ k] in
/-- **The frame of a middle system.** At every level, the factor of the joint graph
at a middle system is a frame torsor of that system, pulled back to the realized
line along the actual pass of the desk. -/
theorem middle_level (q : μ) (j : ℕ) :
    IsFrameTorsor ((Fm q).integral.pull
        ((E.withFrames (Fm q)).toDesk Y (A.atMiddle E Fm Y R q))).onAnchorZ j
      ((R.frames (.inl (.inr q))).level j) :=
  (E.withFrames (Fm q)).atLevel Y (A.atMiddle E Fm Y R q) j

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
