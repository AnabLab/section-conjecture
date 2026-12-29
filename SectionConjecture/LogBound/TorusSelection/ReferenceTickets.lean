import SectionConjecture.LogBound.SeedEstimates.ReferenceDepth
import SectionConjecture.LogBound.TorusSelection.JointTickets

/-!
# The original and rebased marked columns at the same horizontal tickets

Trmark 7–31, 188–211 and 345–346. Use the chosen endpoint corrections
on the original horizontal factor. The precision loss is fixed for all
references before either endpoint, either ticket or the route.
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

namespace Horizontal

namespace Placement
variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d r₀ : ℕ}
    {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)} {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)}
    {plan : CentralPlan ok D Z F s} (a : plan.ArithmeticMarking)
    {H : Horizontal B} (E : H.Placement D.1)

variable {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : ((E.marked a).adjoin Y).Realization r)

private abbrev referenceDeskSlot (S : SeedInput B ε) (H : Horizontal B) :
    (S.addHorizontal H).Seed := none

local notation "extra" => referenceDeskSlot S H
local instance referenceDeskRing : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance referenceDeskDomain : IsDomain ((S.addHorizontal H).T extra) := H.domain

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- The original desk input, including both docks, determines the marked
matrix of every presentation at the requested level. Apply to the
original and rebased columns together, indexed by `Option ι`. -/
theorem read_references {ι : Type} [Finite ι]
    {panels : ι → Panel 2 D.1 (PeriodFlags.Ix h d r₀)}
    {plans : ∀ i, CentralPlan ok D (panels i) F s}
    (refs : ∀ i, PreparedTilt (plans i)) :
    ∃ loss : ℕ, ∀ (p₀ : EmbeddingReturn (R.line extra).cage.W)
      (q : EmbeddingReturn D.1), E.ReadsReturn a Y R p₀ q →
      let π := DeskProjection.projection (R.line extra).cage
      let ρ := ((E.marked a).toDesk Y R).comp (R.line extra).cage.gate
      let v := ρ.lift (π.lift p₀.x)
      let w := ρ.lift (π.lift p₀.y)
      let W := (R.line extra).cage.W
      ∃ (ev : D.1.loc q.x = D.1.loc v) (ew : D.1.loc w = D.1.loc q.y),
      ∀ {j len : ℕ} (hj : len + loss ≤ j)
        (_z : Line (W.loc W.zero).toRingHom (W.loc p₀.y).toRingHom)
        (x : (R.lines.line extra).cage.W.Fiber p₀.x ((R.frames extra).level j))
        (y : (R.lines.line extra).cage.W.Fiber p₀.y ((R.frames extra).level j))
        {t : W.A →+* ℂ} (c : Line (W.loc p₀.y).toRingHom t)
        (q₁ : Line (W.loc W.zero).toRingHom t),
        let red := GeneralLinearGroup.map (n := s.root.n.α)
          (PadicInt.toZModPow (len + loss))
        let value := red (a.input w q.y (D.1.dock ew)) *
          ((E.pair a Y R j).continued p₀.x p₀.y p₀.route x y c q₁ hj *
            red (a.input q.x v (D.1.dock ev)))
        red (a.input q.x q.y q.route) = value ∧
          ∀ path, red (a.input q.x q.y path) = value → ∀ i : ι,
            let cols := (refs i).cols
            GeneralLinearGroup.map (PadicInt.toZModPow len)
                (cols.a.markedMatrix cols.b q.x q.y q.route) =
              GeneralLinearGroup.map (PadicInt.toZModPow len)
                (cols.a.markedMatrix cols.b q.x q.y path) := by
  obtain ⟨loss, bound⟩ := a.references_depth refs
  refine ⟨loss, ?_⟩
  intro p₀ q ok₀ π ρ v w W
  obtain ⟨ev, ew, readings⟩ := ok₀
  refine ⟨ev, ew, ?_⟩
  intro j len hj z x y t c q₁ red value
  have heq := readings hj z x y
  rw [← (E.pair a Y R j).continued_eq p₀.x p₀.y p₀.route z x y c q₁ hj] at heq
  exact ⟨heq, fun path eq i => bound i len (len + loss) le_rfl q.x q.y q.route path
    (heq.trans eq.symm)⟩

end Placement
end Horizontal
end
end SectionConjecture.LogBound.TorusSelection.Coverage
