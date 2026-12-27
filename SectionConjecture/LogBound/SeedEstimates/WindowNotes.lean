import SectionConjecture.LogBound.SeedEstimates.SampleWalk
import SectionConjecture.LogBound.SeedEstimates.LandingTable

/-!
# The composite displaced table in the realized evaluation

A compact window and a presentation of the ordinary curves suffice.
At the specified landing the grade is forced by the Betti comparison.
The active flag is forced by the reading of the same occurrence.
The reference picks and all phase labels remain those of the sample.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z v v'

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests

variable {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

variable {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    {band : ℕ → Region} (pick : ∀ c i, R c (band i).len)

theorem window_notes (l : p.Charts) (u : p.Curves) (W : Set E.1.Mark) (hW : IsCompact W)
    {ρ : ℝ} (hr : 0 < ρ)
    (matchU : ∀ x (y : EmbeddingReturn E.1), y.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      p.fuelRead l u x y z = ⟨(p.tree.input x).2.n, (at_code.{z,v} p h x).2.walk y z⟩) :
    let q := requests.{z,v} p h
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) x K j => atLanding (w i ν x K j)
    let g := table p h ℓ land (fun x => (at_code.{z,v} p h x).1)
    let Q := Finset.univ.sup fun x => (q x).exponent
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {s : Stage E.1.A (EmbeddingReturn E.1) S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X L D)
      {C : Type v'} (Φ : p.tree.VertexFrames S C) (y : C → ★(EmbeddingReturn E.1)),
      p.atFuel l u y ev Φ →
      ∀ {measured : Set S.Pick} {jump : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference s measured (jump x j))
      (π : C → S.Pick) (c : C), π c ∈ measured → ☆((⬡(y c)).y ∈ W) →
      let input := fun x j => PairRequest.Reference.atReference.{z,v} (a x j)
      let node := fun x => ((q x).run (input x)).node x
      ev.node = node →
      ∀ (hj : ∀ x, ixOf (node x).J = ☆((p.tree.input x).1)) (i : ★ℕ)
        {β : ★ℝ} {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C →
      (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
      ∀ (ok : β ∈ Set.Icc S.b₀ S.b₁)
        (Z : p.tree.Code → CentreMatrix S C) (ph : ★Spin → S.Phase β),
      (∀ x, GradingAt (p.tree.input x).2.shot (y c) (Z x c (node x).Y)) →
      (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
        (ph θ).sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) ∧
        (ph θ).turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ))) →
      ∀ x (t : ★(A i) × ★Spin), ∃ d,
        NoteAt π (diagonalNode (node x) (Z x c (node x).Y))
          (fun y => Φ (p.tree.leafVertex x) y (node x).Y (node x).G (node x).E) k Q c ok (ph t.2)
          (placed (hj x) (seats x) i ☆(M5.flagsAt g ℓ i ⬡(t.1) ⬡(t.2))) d := by
  intro q seats land g Q
  have paid := landing_table.{z,v,0,v'} p h ℓ w (band := band) pick
  have windows := charts_at.{z,v} p h W hW
  have compare := sample_walk.{z,v,v'} p h l u W hr matchU
  dsimp only at windows compare
  have arrive (x : p.tree.Code) :
      ∀ᵂ M, ∀ (i : ★ℕ) (ν : ★(A i)) (y : ★(EmbeddingReturn E.1)),
        ☆((w i ν x (band i) (pick x i)).y = y.y) →
        ☆((⬡(☆(w i ν x (band i) (pick x i)))).y = y.y) := by
    eventually M =>
    intro i ν y same
    transfer +merge [same]
    exact same
  have arriveAll := Filter.eventually_all.mpr arrive
  have unique := Filter.eventually_all.mpr fun x =>
    GradingAt.unique (p.tree.input x).2.shot
  dsimp only at paid
  eventually M =>
  intro _ _ _ S s I _ _ _ X L D ev C Φ y fuel measured jump a π c mem hc input node hn
    hj i β b k o lim depth common ok Z ph grad labels
  have := o.giant
  obtain ⟨t, marked, walk, read⟩ := ‡windows a (π c) mem (y c) hc
  refine (‡paid input π c (D := fun _ => Unit) t).2 hj i o lim depth ?_
    ok (fun x => Φ (p.tree.leafVertex x)) Z ph ?_ labels ?_
  · intro x ν
    refine ⟨(), fun j => read x j ☆(w i ν x (band i) (pick x i)) ?_⟩
    exact ‡arriveAll x i ν (y c) (common x ν)
  · exact fun x => ‡unique x (y c) (grad x) (marked x)
  · exact fun x θ => ‡compare ev Φ y fuel a t c hc hn walk x (ph θ) o

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
