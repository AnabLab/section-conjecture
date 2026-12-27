import SectionConjecture.LogBound.SeedEstimates.WalkRadius
import SectionConjecture.LogBound.SeedEstimates.PlanWindows

/-!
# Compare the displaced analytic flag in the original occurrence frame

Use the prescribed ordinary curves, with their common positive
radius, and the actual leaf assignment of the realized evaluation.
No second choice of the displaced degrees or of a sector is made.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open scoped LaurentSeries

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

namespace Requests

theorem sample_walk (l : p.Charts) (u : p.Curves) (W : Set E.1.Mark)
    {ρ : ℝ} (hr : 0 < ρ)
    (matchU : ∀ x (y : EmbeddingReturn E.1), y.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      p.fuelRead l u x y z = ⟨(p.tree.input x).2.n, (at_code.{z,v} p h x).2.walk y z⟩) :
    let q := requests.{z,v} p h
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {s : Stage E.1.A (EmbeddingReturn E.1) S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X L D)
      {C : Type w} (Φ : p.tree.VertexFrames S C) (y : C → ★(EmbeddingReturn E.1)),
      p.atFuel l u y ev Φ →
      ∀ {measured : Set S.Pick} {jump : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference s measured (jump x j))
      {π : S.Pick} (t : ∀ x j, WindowChart (PairRequest.Reference.atReference.{z,v} (a x j)).lift π Unit)
      (c : C), ☆((⬡(y c)).y ∈ W) →
      let ref := fun x => (q x).run (fun j => PairRequest.Reference.atReference.{z,v} (a x j))
      let leaf := fun x => (at_code.{z,v} p h x).2.landed (fun j => (t x j).data)
      ev.node = (fun x => (ref x).node x) →
      (∀ x z, InSmallDisc (Poly S.k) z →
        WalkAt (n := (p.tree.input x).2.n) (at_code.{z,v} p h x).2.walk (y c) z
          ((leaf x).flag () z)) →
      ∀ x {β : ★ℝ} (σ : S.Phase β) {b : ★Arena} {d : ℕ}
        (_o : OrientationData S.k β b d),
      HEq (Φ (p.tree.leafVertex x) c (ref x).ν.Y (ref x).ν.G (ref x).ν.E σ.s)
        ((leaf x).flag () σ.s) := by
  intro q
  have ord := Filter.eventually_all.mpr fun x =>
    WalkAt.on_window (n := (p.tree.input x).2.n) (at_code.{z,v} p h x).2.walk
      (p.fuelRead l u x) (U := {y | y.y ∈ W}) hr (matchU x)
  have act := Filter.eventually_all.mpr fun x =>
    WalkAt.of_atFuel (n := (p.tree.input x).2.n) (at_code.{z,v} p h x).2.walk p l u x
  eventually M =>
  intro _ _ _ S s I _ _ _ X L D ev C Φ y fuel measured jump a π t c hc ref leaf node walk x β σ b d o
  have := o.giant
  have wet := ‡wet_at_phase σ o
  have eq := ‡ord x (p := y c) (z := σ.s) rfl hc σ.nonzero wet
  apply ‡act x fuel (ref x).ν _ (leaf x) c (y c) σ.s σ.nonzero (congrFun node x)
    ((at_code.{z,v} p h x).2.over_reference (fun j => (a x j).atReference) (t x)) eq
  exact walk x σ.s wet

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
