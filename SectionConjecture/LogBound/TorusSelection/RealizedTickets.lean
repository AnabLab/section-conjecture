import SectionConjecture.LogBound.SeedEstimates.HorizontalTickets
import SectionConjecture.LogBound.TorusSelection.HorizontalFrames

/-!
# The arithmetic input on the extra horizontal vertex

Trmark 189–211, 372–379. Install the cleared source lattice once,
before realization. At every chosen level take the tickets from the
realized seed itself. The changes of frame at the two ordered marks
therefore act on the factor actually present in the graph.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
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
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

/-- The geometric data of the extra vertex, before the choice of
the arithmetic input and before any level is assigned. -/
structure Horizontal.Placement (H : Horizontal B) (J : Hall) where
  C : Cage J
  ψ : J.A →+* H.T
  line_eq : C.map ψ = H.Q
  const : ∀ x : J.E, ∃ u : k, H.emb u = x ∧
    ψ (algebraMap J.E J.A x) = H.lift (Polynomial.C (B.spreadChart (MvPolynomial.C u)))

namespace Horizontal.Placement

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d r₀ : ℕ}
    {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)} {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)}
    {plan : CentralPlan ok D Z F s} (a : plan.ArithmeticMarking)
    {H : Horizontal B} (E : H.Placement D.1)

/-- Choose the projection and the original integral system on the desk.
This desk can be adjoined to the family before taking its graph. -/
def marked : H.Desk where
  D := D.1
  C := E.C
  ψ := E.ψ
  line_eq := E.line_eq
  const := E.const
  h := DeskProjection.projection E.C
  projection := DeskProjection.projection_hom E.C
  F := SeedFrames.ofIntegral a.integral

variable {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : ((E.marked a).adjoin Y).Realization r)

private abbrev horizontalIndex (S : SeedInput B ε) (H : Horizontal B) :
    (S.addHorizontal H).Seed := none

local notation "extra" => horizontalIndex S H
local instance horizontalRing : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance horizontalDomain : IsDomain ((S.addHorizontal H).T extra) := H.domain


/-- Use the specified full frame of the realized graph on the input side. -/
def pair (j : ℕ) : a.Pair ((E.marked a).toDesk Y R) j :=
  a.withInput _ ((R.frames extra).level j) ((E.marked a).atLevel Y R j)

omit [Algebra.IsAlgebraic ℚ k] in
theorem pair_input (j : ℕ) :
    (E.pair a Y R j).U = (R.frames extra).level j := rfl

omit [Tangent.Current] in
private theorem same_tag {J : Hall} {I : Type} [Fintype I] [DecidableEq I]
    {X₀ X₁ : ArithmeticSystem 2 J I} {h₀ : X₀.Integral} {h₁ : X₁.Integral}
    (eq : X₀ = X₁) {j : ℕ} {T : Torsor J.A (GL I (ZMod (2 ^ j)))}
    (t₀ : LevelTorsors.IsFrameTorsor h₀.onAnchorZ j T)
    (t₁ : LevelTorsors.IsFrameTorsor h₁.onAnchorZ j T) (v : J.Mark) :
    t₀.tag.frame v = t₁.tag.frame v := by
  subst X₁
  rfl

local instance : Digit := ⟨2, Nat.prime_two⟩

omit [Tangent.Current] in
private theorem tower_tag {J : Hall} (T : SeedFrames J)
    {X₀ : ArithmeticSystem 2 J T.I} (h₀ : X₀.Integral) (eq : X₀ = T.system)
    (j : ℕ) (v : J.Mark) (t : LevelTorsors.IsFrameTorsor h₀.onAnchorZ j (T.level j)) :
    t.tag.frame v = T.tower.frame j v :=
  same_tag (h₀ := h₀) (h₁ := T.integral) eq t (T.frames j) v


omit [Algebra.IsAlgebraic ℚ k] in
/-- The original tag of the realized frame tower survives the
identification of the iterated pullback with the composite one. -/
theorem pair_tag (j : ℕ) (v : (R.line extra).cage.W.Mark) :
    (E.pair a Y R j).input.tag.frame v = (R.frames extra).tower.frame j v :=
  tower_tag (R.frames extra) ((E.marked a).F.integral.pull ((E.marked a).toDesk Y R))
    ((E.marked a).F.system.pull_comp (E.marked a).h (R.pass extra)) j v
    ((E.marked a).atLevel Y R j)

omit [Algebra.IsAlgebraic ℚ k] in
/-- The correcting group element acts on the tag used by the joint graph. -/
theorem corrects (j : ℕ) (v : (R.lines.line extra).cage.W.Mark)
    (x : (R.lines.line extra).cage.W.Fiber v ((R.frames extra).level j)) :
    ((R.frames extra).level j).pushSol ((E.pair a Y R j).changeAt v x)
      ((R.frames extra).tower.frame j v) = x := by
  refine (congrArg (fun u => ((R.frames extra).level j).pushSol
    ((E.pair a Y R j).changeAt v x) u) (E.pair_tag a Y R j v).symm).trans ?_
  exact (E.pair a Y R j).changeAt_spec v x

omit [Algebra.IsAlgebraic ℚ k] in
/-- Recover the original arithmetic matrix from the two actual graph
tickets. Both endpoint corrections use this same realized factor. -/
theorem read {j i : ℕ} (hi : i ≤ j) (v w : (R.lines.line extra).cage.W.Mark)
    (q : (R.lines.line extra).cage.W.Route
      ((R.lines.line extra).cage.W.loc v) ((R.lines.line extra).cage.W.loc w))
    (z : Line ((R.lines.line extra).cage.W.loc (R.lines.line extra).cage.W.zero).toRingHom
      ((R.lines.line extra).cage.W.loc w).toRingHom)
    (x : (R.lines.line extra).cage.W.Fiber v ((R.frames extra).level j))
    (y : (R.lines.line extra).cage.W.Fiber w ((R.frames extra).level j)) :
    let π := DeskProjection.projection (R.line extra).cage
    let ρ := ((E.marked a).toDesk Y R).comp (R.line extra).cage.gate
    (E.pair a Y R j).readTickets v w q z x y hi = GeneralLinearGroup.map (PadicInt.toZModPow i)
      (a.input (ρ.lift (π.lift v)) (ρ.lift (π.lift w))
        (ρ.sendLift (π.lift v) (π.lift w) (π.sendLift v w q))) :=
  CentralPlan.ArithmeticMarking.Pair.on_desk (R.line extra).cage (E.pair a Y R j)
    ((E.marked a).toDesk_base Y R) v w q z x y hi

end Horizontal.Placement
end
end SectionConjecture.LogBound.TorusSelection.Coverage
