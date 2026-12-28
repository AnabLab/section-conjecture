import SectionConjecture.LogBound.SeedEstimates.PlanCosts
import SectionConjecture.LogBound.SeedEstimates.WindowBounds

/-!
# One active and dormant assignment before the reading of the measured page

Install the given ordinary estimates and the actual Betti gradings on
the same evaluation. Their cost exponent can be enlarged in advance
to accommodate the original reference and the displaced notes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid OrdinaryTree
open scoped LaurentSeries

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

namespace Requests

theorem window_data (W : Set E.1.Mark) (hW : IsCompact W)
    (l : p.Charts) (r : p.Orders) (u : p.Curves)
    {U : Set (EmbeddingReturn E.1)} (est : p.estimates l r u U) (per : p.periods U) :
    let q := requests.{z,v} p h
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k] {s : Stage E.1.A (EmbeddingReturn E.1) S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X L D)
      {C : Type w} (y : C → ★(EmbeddingReturn E.1))
      {measured : Set S.Pick} {jump : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference s measured (jump x j)),
      let input := fun x j => PairRequest.Reference.atReference.{z,v} (a x j)
      let ref := fun x => (q x).run (input x)
      ev.node = (fun x => (ref x).node x) →
      List.Forall₂ s.sameArrow p.arrows (evaluatedArrows ev) →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) →
      (∀ c, ☆(⬡(y c) ∈ U)) → (∀ c, ☆((⬡(y c)).y ∈ W)) →
      ∃ (Φ : p.tree.VertexFrames S C) (Z : p.tree.CentreMatrices S C),
        p.atFuel l u y ev Φ ∧ p.plays l u y X L D (Φ p.tree.top) ∧
        (∀ c, GradingAt Y (y c) (Z p.tree.top c X)) ∧
        (∀ x c, GradingAt (p.tree.input x).2.shot (y c)
          (Z (p.tree.leafVertex x) c (ev.node x).Y)) ∧
        ∀ π : C → S.Pick, (∀ c, π c ∈ measured) →
          ev.VertexLaws π Φ ∧ ev.CentreEdges π Z ∧
          ∀ n m : ℕ, n ≤ m → p.fuelBound r ≤ m →
            (Finset.univ.sup fun x => (q x).exponent) ≤ m →
            (∀ x, (ref x).ReferenceCosts n) →
            ev.VertexCosts π Φ m ∧ ev.CentreBounds Z m := by
  intro q
  have assign := Plan.installs_of_estimates.{w} p l r u est per
  have grade := Plan.centre_gradings.{w} p
  have bound := window_bounds.{z,v,w} p h W hW
  unfold Plan.installs at assign
  unfold Plan.hasCentreGradings at grade
  dsimp only at bound
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X L D ev C y measured jump a input ref node arrows big hy hw
  obtain ⟨Φ, laws, play, fuel⟩ := ‡assign ev y big hy arrows
  obtain ⟨Z, edges, root, leaf⟩ := ‡grade ev y arrows
  refine ⟨Φ, Z, fuel, play, root, leaf, ?_⟩
  intro π paid
  refine ⟨laws π, edges π, ?_⟩
  intro n m le fit cost before
  refine ⟨‡(Plan.at_fuel_costs est) ev π y Φ m fit big hy (laws π) fuel ?_ ?_,
    ‡bound ev y a π paid hw node Z (edges π) leaf m cost⟩
  · intro i c
    rw [node]
    exact ((before i).mono le).gauge (π c)
  · intro i c
    rw [node]
    exact ((before i).mono le).dormant (π c)

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
