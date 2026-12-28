import SectionConjecture.LogBound.SeedEstimates.WindowNotes
import SectionConjecture.LogBound.SeedEstimates.CentrePage

/-!
# The actual measured page in the displaced window

The prescribed allocation and the note cost come before the stage.
The one page at the root works for the whole family of lifts and spins
and uses the original reference transports at the displaced mark.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open scoped LaurentSeries Alphabet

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

theorem window_page (l : p.Charts) (u : p.Curves) (W : Set E.1.Mark) (hW : IsCompact W)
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
      ∀ (Z : p.tree.CentreMatrices S C) {n : ℕ}, Q ≤ n →
      ev.VertexLaws π Φ → ev.CentreEdges π Z →
      ev.VertexCosts π Φ n → ev.CentreBounds Z n →
      (∀ x, GradingAt (p.tree.input x).2.shot (y c) (Z (p.tree.leafVertex x) c (ev.node x).Y)) →
      ∀ (i : ★ℕ) {β : ★ℝ} {b : ★Arena} {k : ℕ} (o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C →
      (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
      ∀ (ok : β ∈ Set.Icc S.b₀ S.b₁) (ph : ★Spin → S.Phase β),
      (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
        (ph θ).sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) ∧
        (ph θ).turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ))) →
      ∀ {t : Temp} (width : rig.width = t.width), t.lo = 0 → OrientationData.ComesFromEngine b →
      Wide S.k (OrientationData.margin n) (cut band i) →
      let K' := cut band i
      let lw := fun ν : FuelNode S p.tree.Code => LeafSeat.wire K' (p.tree.input ν.tag).1
      let U := (p.tree.recipe.map ev.node).wire K' lw
      let f := fun j : ★(A i) × ★Spin => ☆(M5.flagsAt g ℓ i ⬡(j.1) ⬡(j.2))
      ∃ out : ★(BlockStates (fun x => frameAt p x) R b) → U.Register b,
        Emits (fun j => p.tree.recipe.page (band j) fun x => (seats x).page j) i t.width out ∧
        centreReads π (Φ p.tree.top) (Z p.tree.top) (o.toRegisterModel.recast t width) o.meter
          K' c ok (fun j : ★(A i) × ★Spin => ph j.2) (fun j => out (song o.W (f j))) X L D := by
  intro q seats land g Q
  have notes := window_notes.{z,v,v'} p h ℓ w (band := band) pick l u W hW hr matchU
  dsimp only at notes
  eventually M =>
  intro _ _ _ S s I _ _ _ X L D ev C Φ y fuel measured jump a π c mem hc input node hn
    Z n hQ laws edges costs bounds grad i β b k o lim depth common ok ph labels t width lo warm wide K' lw U f
  have pos : 0 ≤ S.C := le_trans (by positivity) depth
  refine ‡(centre_page seats) ev π Φ Z lim pos laws edges costs bounds hQ o width i
    lo warm wide c ok (fun j : ★(A i) × ★Spin => ph j.2) f ?_
  have idx : ∀ x, ixOf (node x).J = ☆((p.tree.input x).1) := by
    rw [← hn]
    exact fun x => (ev.node_spec x).2.1
  rw [hn] at grad
  have pickNote := ‡notes ev Φ y fuel a π c mem hc hn idx i o lim depth common ok
    (fun x => Z (p.tree.leafVertex x)) ph grad labels
  intro x j
  generalize (ev.node_spec x).2.1 = e
  revert e
  rw [hn]
  intro _
  exact pickNote x j

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
