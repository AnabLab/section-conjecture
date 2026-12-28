import SectionConjecture.LogBound.SeedEstimates.CentreRoot
import SectionConjecture.LogBound.SeedEstimates.WindowData
import SectionConjecture.LogBound.SeedEstimates.WindowPage

/-!
# The measured table at the displaced root

The maximum request exponent, the reference exponent and the ordinary
orders determine the threshold before the window or the branch is chosen. Each realized evaluation gets one matrix
at each displaced mark before the choice of the measured picks. It
serves all spins of all lifts with the nominated landing.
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

theorem window_run (l : p.Charts) (u : p.Curves) (W : Set E.1.Mark) (hW : IsCompact W)
    {ρ : ℝ} (hr : 0 < ρ)
    (matchU : ∀ x (y : EmbeddingReturn E.1), y.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      p.fuelRead l u x y z = ⟨(p.tree.input x).2.n, (at_code.{z,v} p h x).2.walk y z⟩)
    (r : p.Orders) {U : Set (EmbeddingReturn E.1)} (est : p.estimates l r u U)
    (per : p.periods U) (m₀ : ℕ) :
    let q := requests.{z,v} p h
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) x K j => atLanding (w i ν x K j)
    let g := table p h ℓ land (fun x => (at_code.{z,v} p h x).1)
    let m₁ := max (max (Finset.univ.sup fun x => (q x).exponent) m₀) (p.fuelBound r)
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k] {s : Stage E.1.A (EmbeddingReturn E.1) S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X L D)
      {C : Type v'} (y : C → ★(EmbeddingReturn E.1))
      {measured : Set S.Pick} {jump : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference s measured (jump x j)),
      let input := fun x j => PairRequest.Reference.atReference.{z,v} (a x j)
      let ref := fun x => (q x).run (input x)
      ev.node = (fun x => (ref x).node x) →
      List.Forall₂ s.sameArrow p.arrows (evaluatedArrows ev) →
      X.Still → (∀ x, (ref x).ReferenceCosts m₀) →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) →
      (∀ c, ☆(⬡(y c) ∈ U)) → (∀ c, ☆((⬡(y c)).y ∈ W)) →
      ∃ H : C → GL I (★ℂ), (∀ c, GradingAt Y (y c) (H c)) ∧
      ∀ π : C → S.Pick, (∀ c, π c ∈ measured) →
      ∀ n, m₁ ≤ n → ∀ c : C,
      ∀ (i : ★ℕ) {β : ★ℝ} {b : ★Arena} {k : ℕ} (o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C →
      (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
      ∀ (_ok : β ∈ Set.Icc S.b₀ S.b₁) (ph : ★Spin → S.Phase β),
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
        p.rootMeasured l u (y c) (π c) (atCentre X (H c)) D
          (o.toRegisterModel.recast t width) o.meter K'
          (fun j : ★(A i) × ★Spin => ph j.2) (fun j => out (song o.W (f j))) := by
  intro q seats land g m₁
  have page := window_page.{z,v,v'} p h ℓ w (band := band) pick l u W hW hr matchU
  have assign := window_data.{z,v,v'} p h W hW l r u est per
  dsimp only at assign
  dsimp only at page
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X L D ev C y measured jump a input ref node arrows fixed before
    big hy hw
  obtain ⟨Φ, Z, fuel, play, root, leaf, cost⟩ := ‡assign ev y a node arrows big hy hw
  refine ⟨fun c => Z p.tree.top c X, root, ?_⟩
  intro π paid n hn c i β b k o lim depth common ok ph labels t width lo warm wide K' lw V f
  obtain ⟨laws, edges, bounds⟩ := cost π paid
  obtain ⟨hq, hm₀⟩ := max_le_iff.mp (max_le_iff.mp hn).1
  have fit := (max_le_iff.mp hn).2
  obtain ⟨co, cb⟩ := bounds m₀ n hm₀ fit hq before
  obtain ⟨out, emit, read⟩ := ‡page ev Φ y fuel a π c (paid c) (hw c) node Z hq laws edges co cb
    (fun x => leaf x c) i o lim depth common ok ph labels width lo warm wide
  have pos : 0 ≤ S.C := le_trans (by positivity) depth
  have sector : ∀ {β} (σ : S.Phase β), Holds (Poly S.k) σ.sector :=
    fun σ => ‡Displaced.sector_poly Giant.huge lim pos σ
  have rootCost := (Evaluation.centre_reads_at.{1,0,v'} ev sector π Φ laws co Z edges cb).1
  exact ⟨out, emit, play.measured_at_centre fixed rootCost read⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
