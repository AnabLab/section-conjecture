import SectionConjecture.LogBound.SeedEstimates.WindowRun
import SectionConjecture.LogBound.SeedEstimates.RootSpins

/-!
# The spin comparison for one displaced root

The bound depends only on the ordinary requests, orders and reference cost.
At a prescribed landing fix the full ordinary table, the two actual
depths and one sheet. Measure the original expression through its
finite tree and put both flags in the specified display coordinates.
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
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests

variable {nF : FI} {Y : EmbeddingReturn E.1 → PointComparison nF}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ nF}
    (p : Plan (Plan.evaluations E.1) nF Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

variable {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    (b : CentralBand) (len : ℕ → ℕ) (pick : ∀ c i, R c (b.preimage (len i)).len)
    {O : ℕ → Arena} (marks : ∀ i, ℤ → ComplexState (O i) GridInputs.cap Unit)

local notation "J" => Ix.E (columns nF)



set_option maxHeartbeats 400000 in
theorem window_spins (l : p.Charts) (u : p.Curves) (W : Set E.1.Mark) (hW : IsCompact W)
    {ρ : ℝ} (hr : 0 < ρ)
    (matchU : ∀ x (y : EmbeddingReturn E.1), y.y ∈ W → ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
      p.fuelRead l u x y z = ⟨(p.tree.input x).2.n, (at_code.{z,v} p h x).2.walk y z⟩)
    (r : p.Orders) {U : Set (EmbeddingReturn E.1)} (est : p.estimates l r u U)
    (per : p.periods U) (m₀ : ℕ)
    (basis : GL nF.α ℤ) (b₁ : GL nF.α ℂ)
    (eq : basis.val.map (Int.castRingHom ℂ) = b₁.val) :
    let band := fun i => b.preimage (len i)
    let q := requests.{z,v} p h
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) x K j => atLanding (w i ν x K j)
    let g := table p h ℓ land (fun x => (at_code.{z,v} p h x).1)
    let m₁ := max (max (Finset.univ.sup fun x => (q x).exponent) m₀) (p.fuelBound r)
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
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
      ∀ n, m₁ ≤ n → (OrientationData.margin n : ℝ) ≤ b.reach →
      ∀ c : C, ∀ (i : ★ℕ) {a₀ : ℕ} {β : ★ℝ} (m : GridSystem S.k ☆(O i) a₀)
        (hβ : m.Generic β) (width : rig.width = diskCap.width)
        (_ok : β ∈ Set.Icc S.b₀ S.b₁),
      S.k = ☆((len i ^ 2 : ℕ) : ℝ) → OnSheet marks i m.W →
      ☆((ℓ i).S true) = S.k ^ β → ☆((ℓ i).S false) = S.C * S.k →
      Limited S.C → 2 * ((a₀ + 3 : ℕ) : ★ℝ) ≤ S.C → OrientationData.ComesFromEngine ☆(O i) →
      (∀ x (ν : ★(A i)), ☆((w i ν x (band i) (pick x i)).y = (⬡(y c)).y)) →
      ∀ (j : nF.α ≃ J) (e : nF.α ≃ I), Coordinates nF j → Coordinates nF e →
      ∀ {cl : ★ℝ → Prop} [Alcove cl] (A₀ : AnalyticFrame cl J)
        (H₀ : GL J (★ℝ)) (T : GL J (★ℤ_[2])) (refCase : Case J) (μ : J → ℝ),
      let f := toTable (m := nF) basis (j.symm.trans e).symm
      let back := fromTable (m := nF) basis (j.symm.trans e).symm
      let G := push ((f.map zReal).map cxMap) (quiescent (H c))
      BoundLE cl (Subpower (sExp ☆((ℓ i).S true))) →
      (∀ z, z ≠ 0 → InSmallDisc cl z →
        A₀.F z = asFlt ℂ J ✧(push b₁.val (p.read l u ⬡(y c) z))) →
      ComparisonGauge (Subpower S.k) (D (π c)) H₀ (f.map zReal) →
      ComparisonGauge (Subpower S.k) H₀ (D (π c)) (back.map zReal) →
      Active.Markers S.k refCase μ → GaugeClose (Subpower S.k) H₀ refCase.D →
      OnSpins p.tree.recipe (fun i x => (seats x).page i) b len nF marks g ℓ i m hβ width A₀ G H₀ T := by
  intro band q seats land g m₁
  have run := window_run.{z,v,v'} p h ℓ w (band := band) pick l u W hW hr matchU
    r est per m₀
  have place := M5.root_spins p l u (fun i x => (seats x).page i) b len marks g ℓ basis b₁ eq
  dsimp only at run
  eventually M =>
  intro _ _ _ _ _ _ S _ s I _ _ _ X L D ev C y measured jump a input ref node arrows fixed before
    big hy hw
  obtain ⟨H, grade, measuredPage⟩ := ‡run ev y a node arrows fixed before big hy hw
  refine ⟨H, grade, ?_⟩
  intro π paid n hn room c i a₀ β m hβ width ok height sheet sample cusp lim depth warm common
    j e hj he cl _ A₀ H₀ T refCase μ f back G sub active fwd rev markers gauge
  have pow : S.k = ☆((⬡(☆(len i)) ^ 2 : ℕ) : ℝ) := by
    rw [height]
    transfer +merge
    rfl
  have wide : Wide S.k (OrientationData.margin n) (cut band i) := by
    have ks : cut band i = ☆(b.preimage ⬡(☆(len i))) := by
      unfold cut band
      transfer +merge
      rfl
    rw [ks]
    exact (‡(CentralBand.wide_both b) ☆(len i) pow m.huge_k _ room).2
  refine ‡place (atCentre X (H c)) D (π c) (y c) i m hβ width sheet sample cusp j e hj he
    A₀ H₀ T refCase μ sub active fwd rev markers gauge wide.1 ?_
  intro ph labels
  let o : OrientationData S.k β ☆(O i) a₀ := ⟨m, hβ⟩
  obtain ⟨out, emit, read⟩ := measuredPage π paid n hn c i o lim depth common ok ph labels
    width ‡diskCap_lo warm wide
  exact ⟨_, out, emit, read⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
