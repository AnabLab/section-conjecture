import SectionConjecture.LogBound.SeedEstimates.JointApplication
import SectionConjecture.LogBound.SeedEstimates.AtLift

/-!
# The joint reading at every good landing on the retained event
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open JointPlan.Centres.WireSide Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable [Tangent.Current]

namespace LivePlan

open Filter Topology JointPlan.Centres.Restriction MarkedWires MeasuredFlags

variable {V : Flags.Survey} {sch : V.Schedule}

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

omit [Tangent.Current] in
/-- A single bad section on a large subset suffices. No cardinality
bound on the fibres, or nonemptiness of the good subsets, is needed. -/
private theorem all_good {Λ : ℕ → Type} [∀ i, Nonempty (Λ i)] {L : Ultrafilter ℕ}
    {retained : Set ℕ} (hr : retained ∈ L.toFilter) (good : ∀ i, Set (Λ i))
    {P : ∀ i, Λ i → Prop}
    (one : ∀ a : ∀ i, Λ i, ∀ S ∈ L.toFilter, S ⊆ retained →
      (∀ i ∈ S, a i ∈ good i) → ∀ᶠ i in L.toFilter, P i (a i)) :
    ∀ᶠ i in L.toFilter, i ∈ retained ∧ ∀ l ∈ good i, P i l := by
  classical
  refine Filter.Eventually.and hr ?_
  by_contra bad
  have fails : ∀ᶠ i in L.toFilter, ∃ l ∈ good i, ¬ P i l := by
    filter_upwards [Ultrafilter.eventually_not.mpr bad] with i hi
    exact not_forall.mp hi |>.imp fun _ e => not_imp.mp e
  let S := {i | i ∈ retained ∧ ∃ l ∈ good i, ¬ P i l}
  have large : S ∈ L.toFilter := Filter.Eventually.and hr fails
  have failAt : ∀ i ∈ S, ∃ l ∈ good i, ¬ P i l := fun _ hi => hi.2
  choose! a ha he using failAt
  obtain ⟨i, hi, ok⟩ := (Filter.Eventually.and large
    (one a S large (fun _ hi => hi.1) ha)).exists
  exact he i hi ok

set_option maxHeartbeats 400000 in
/-- Choose the grid before any landings. The set of good lifts may
vary with the index. Each pattern is shared by every occupied marking
of its lift. -/
theorem at_each_landing
    (Q : GridInputs.Input sch) (J : Scales.Band) (v₁ : ℕ → ℕ)
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr)
    (σ : ℕ → ℝ) (hσ : ∀ᶠ i in Q.Z.U.toFilter, σ i ∈ Active.interval J)
    (W' : ∀ i, LocalScale (Q.engine i).arena)
    (grid : G.OnGrid (fun i => sch.scale i ^ 2) v₁ J σ W') :
    let O₀ := fun i => (Q.engine i).arena
    let len := sch.scale
    let u := fun i => len i ^ 2
    ∀ {K : IntermediateField ℚ ℂ} {Z : SystemData}
      {D₁ : Desk K} {d E : Subtype (principal D₁)} {N₁ : Generators d} {B : Tests N₁}
      (s : LivePlan (admissible d B.selection) E)
      {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
      (W : Set E.1.Mark) (_hW : IsCompact W)
      (win : (s.table π onto).Window s.plan) (_window : win.W = {v | v.y ∈ W})
      (_spec : win.Specializes)
      (wt : s.root.n.α → ℤ) (cap mref : ℕ) (f : Pass E.1 Z.X.H)
      (r : Z.X.H.A) (T : Set E.1.A)
      (_home : HomeOn Z r)
      (_live : IssuedOn.{z,v,0} (B := B) (Z := Z) s W win wt cap mref f r T),
    let p := s.plan
    let req := requests.{z,v} (B := B) p s.allowed
    let ass := fun a => at_code.{z,v} (B := B) p s.allowed a
    ∀ c : ℕ, 1 ≤ c →
    ∀ (U : Ultrafilter (Active.Stage u v₁ c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ {Λ : ℕ → Type} [∀ i, Nonempty (Λ i)] (good : ∀ i, Set (Λ i))
      (ρ : ∀ i, Λ i → EmbeddingReturn E.1) (retained : Set ℕ), retained ∈ Q.Z.U.toFilter →
    ∀ {I X O : FI} {h t r₀ : ℕ} {M₀ : ∀ i, Λ i → Matrices s.root.n I X O h t r₀}
      (raw : ∀ i l, RawBlocks (M₀ i l)),
      (∀ i ∈ retained, ∀ l ∈ good i,
        win.Lands (ρ i l) (raw i l).activeMoving (raw i l).dormantMoving) →
      (∀ i ∈ retained, ∀ l ∈ good i, ∀ j, (M₀ i l).moving j = (wt j : ℝ) / 2) →
    ∀ (b : CentralBand) (side : WireSide s.root.n h t r₀ b) (energy : ℝ) (levels : ℕ),
      (OrientationData.margin cap : ℝ) ≤ b.reach →
      (OrientationData.margin b.radius : ℝ) ≤ b.reach → b.radius + 1 ≤ N →
      b.twist = 200 * (r₀ : ℝ) + energy - r₀ →
    let Z₀ := systems s.root.n h t r₀ I X O
    ∀ {H : ∀ i, Λ i → Ranks.Hodge h t r₀} (hodge : ∀ i l, HodgeData Z₀.shape (H i l))
      (D : ∀ i, Λ i → Display Z₀.shape) (x : ∀ i, Λ i → Smooth s.root.n.α),
    let L := fun i l => LongBlocks.ofRaw (hodge i l) energy (raw i l)
    (∀ i ∈ retained, ∀ l ∈ good i, FullLift.bounded b.radius (L i l) (D i l)) →
    ∀ {A : ∀ i, Λ i → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ∀ i, Λ i → PrescribedBranch ℂ)
      (w : ∀ i l, A i l → ∀ a (K : Region), R a K.len → EmbeddingReturn E.1)
      (pick : ∀ a i, Λ i → R a (b.preimage (len i)).len)
      (C C' : ∀ i, Λ i → ℝ) (D₀ ε κ : ℝ),
    0 < ε → 0 < κ →
    (∀ᶠ i in Q.Z.U.toFilter, ∀ l ∈ good i,
      (ℓ i l).S = Transport.GridEstimates.pitch (u i) (C i l) (σ i) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C i l ∧ C i l ≤ D₀ ∧ ((c + 3 : ℕ) : ℝ) ≤ C' i l) →
    let band := fun i => b.preimage (len i)
    let seats := fun i l => allocation p (band := fun _ => band i) (fun a _ => pick a i l)
    let g := fun i l (ν : A i l) a (K : Region) (j : R a K.len) =>
      (ass a).1.atReturn (ℓ i l) (atLanding (w i l ν a K j))
    let marks := fun i (j : ℤ) => W' i (j, -j)
    let Pt : ∀ i, Λ i → O₀ i (Band.regionWire (b.band (len i)) s.root.n).X :=
      fun i l => movingTarget (side.family I X O) levels Q b.radius G.sheet u σ i (L i l)
        (renameP (b.band (len i)) (x i l).moveZ⁻¹)
    (∀ i ∈ retained, ∀ l ∈ good i, ∀ ν a, (w i l ν a (band i) (pick a i l)).y = (ρ i l).y) →
    ∀ᶠ i in Q.Z.U.toFilter, i ∈ retained ∧ ∀ l ∈ good i,
      AdmitsAt p.tree.recipe (fun a => (seats i l a).page i) b (len i) s.root.n
        (marks i) (g i l) (ℓ i l) (C' i l) ε κ (Pt i l) ∧
      ∀ ν a, let y := w i l ν a (band i) (pick a i l)
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i l) y)).Home (ℓ i l)
          ((ass a).1.direct (ℓ i l) (atLanding y)) ((ass a).1.direct (ℓ i l) (atLanding y)) := by
  intro O₀ len u K Z D₁ d E N₁ B s ι _ π onto W hW win window spec wt cap mref f r T home live
    p req ass c hc U hU hidx hz Λ _ good ρ retained hr I X O h t r₀ M₀ raw lands weights
    b side energy levels room disp wide twist Z₀ H hodge D x L bounded A R ℓ w pick C C'
    D₀ ε κ hε hκ pitch band seats g marks Pt same
  apply all_good hr good
  intro e S large sub chosen
  have event := at_selected_grid.{z,v} Q J v₁ G σ hσ W' grid
    (B := B) s W hW win window spec wt cap mref f r T home live c hc U hU hidx hz
    (fun i => ρ i (e i)) S large (fun i => raw i (e i))
    (fun i hi => lands i (sub hi) _ (chosen i hi))
    (fun i hi => weights i (sub hi) _ (chosen i hi)) b side energy levels room disp wide twist
    (fun i => hodge i (e i)) (fun i => D i (e i)) (fun i => x i (e i))
    (fun i hi => bounded i (sub hi) _ (chosen i hi))
    (A := fun i => A i (e i)) (R := R) (fun i => ℓ i (e i))
    (fun i => w i (e i)) (fun a i => pick a i (e i))
    (fun i => C i (e i)) (fun i => C' i (e i)) D₀ ε κ hε hκ
    ((Filter.Eventually.and large pitch).mono fun i hi => hi.2 _ (chosen i hi.1))
    (fun i hi => same i (sub hi) _ (chosen i hi))
  exact event.mono fun _ hi => hi.2

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
