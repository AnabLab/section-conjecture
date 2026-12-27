import SectionConjecture.LogBound.SeedEstimates.DiagonalTest
import SectionConjecture.LogBound.SeedEstimates.NamedTarget
import SectionConjecture.LogBound.SeedEstimates.LiveIssued
import SectionConjecture.LogBound.SeedEstimates.OnWindow
import SectionConjecture.LogBound.SeedEstimates.IssuedGrid
import SectionConjecture.LogBound.SeedEstimates.IssuedReset
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding
import SectionConjecture.LogBound.SeedEstimates.GridPitch

/-!
# Test A on the issued data

Use one retained event for the original shifted moving register and for
every occupied grade of the diagonal table. The raw antidiagonal and
the probe sheet remain separate throughout the proof.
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

set_option maxHeartbeats 400000 in
/-- The joint reading for a specified represented grid. Open the retained
certificate once to use this for both the common and the arc data. -/
theorem at_selected_grid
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
    ∀ (ρ : ℕ → EmbeddingReturn E.1) (retained : Set ℕ), retained ∈ Q.Z.U.toFilter →
    ∀ {I X O : FI} {h t r₀ : ℕ} {M₀ : ℕ → Matrices s.root.n I X O h t r₀}
      (raw : ∀ i, RawBlocks (M₀ i)),
      (∀ i ∈ retained, win.Lands (ρ i) (raw i).activeMoving (raw i).dormantMoving) →
      (∀ i ∈ retained, ∀ j, (M₀ i).moving j = (wt j : ℝ) / 2) →
    ∀ (b : CentralBand) (side : WireSide s.root.n h t r₀ b) (energy : ℝ) (levels : ℕ),
      (OrientationData.margin cap : ℝ) ≤ b.reach →
      (OrientationData.margin b.radius : ℝ) ≤ b.reach → b.radius + 1 ≤ N →
      b.twist = 200 * (r₀ : ℝ) + energy - r₀ →
    let Z₀ := systems s.root.n h t r₀ I X O
    ∀ {H : ℕ → Ranks.Hodge h t r₀} (hodge : ∀ i, HodgeData Z₀.shape (H i))
      (D : ℕ → Display Z₀.shape) (x : ℕ → Smooth s.root.n.α),
    let L := fun i => LongBlocks.ofRaw (hodge i) energy (raw i)
    (∀ i ∈ retained, FullLift.bounded b.radius (L i) (D i)) →
    ∀ {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
      (w : ∀ i, A i → ∀ a (K : Region), R a K.len → EmbeddingReturn E.1)
      (pick : ∀ a i, R a (b.preimage (len i)).len)
      (C C' : ℕ → ℝ) (D₀ ε κ : ℝ),
    0 < ε → 0 < κ →
    (∀ᶠ i in Q.Z.U.toFilter,
      (ℓ i).S = Transport.GridEstimates.pitch (u i) (C i) (σ i) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C i ∧ C i ≤ D₀ ∧ ((c + 3 : ℕ) : ℝ) ≤ C' i) →
    let band := fun i => b.preimage (len i)
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) a K j => atLanding (w i ν a K j)
    let g := Requests.table (B := B) p s.allowed ℓ land (fun a => (ass a).1)
    let marks := fun i (j : ℤ) => W' i (j, -j)
    let Pt : ∀ i, O₀ i (Band.regionWire (b.band (len i)) s.root.n).X :=
      fun i => movingTarget (side.family I X O) levels Q b.radius G.sheet u σ i (L i)
        (renameP (b.band (len i)) (x i).moveZ⁻¹)
    (∀ i ∈ retained, ∀ ν a, (w i ν a (band i) (pick a i)).y = (ρ i).y) →
    ∀ᶠ i in Q.Z.U.toFilter,
      i ∈ retained ∧
      i ∈ admits p.tree.recipe (fun i a => (seats a).page i) b len s.root.n marks g ℓ C' ε κ Pt ∧
      ∀ ν a, let y := w i ν a (band i) (pick a i)
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i) y)).Home (ℓ i)
          ((ass a).1.direct (ℓ i) (atLanding y)) ((ass a).1.direct (ℓ i) (atLanding y)) := by
  intro O₀ len u K Z D₁ d E N₁ B s ι _ π onto W hW win window spec wt cap mref f r T home live p req ass
    c hc U hU hidx hz ρ retained hr I X O h t r₀ M₀ raw lands weights
    b side energy levels room disp wide twist Z₀ H hodge D x L bounded A R ℓ w pick C C'
    D₀ ε κ hε hκ pitch band seats land g marks Pt same
  have source := win.source_on_retained spec ρ retained raw lands
  have inside (i : ℕ) (hi : i ∈ retained) : (ρ i).y ∈ W := by
    have hp := (lands i hi).inside
    rw [window] at hp
    exact hp
  let y := fun i (ν : A i) a => w i ν a (band i) (pick a i)
  have diagonal := s.diagonal_test.{z,v} (B := B) hW ρ retained inside ℓ y same
  have measurement := live ρ retained raw source b.radius b len room disp ℓ w pick
    marks C' ε κ Pt hε hκ
  have reset := issued_reset Q G.sheet σ levels b side hodge energy raw x wt retained D
    twist bounded weights
  have target := named_target Q G.sheet s.root.n b len b.radius Pt
  have arena := measured_arena Q W' G.sheet
  obtain ⟨a, ha, _, stages⟩ := home
  let event := admits p.tree.recipe (fun i x => (seats x).page i) b len s.root.n marks g ℓ C' ε κ Pt
  let reads := {i | ∀ ν l, let p := y i ν l
    ((ass l).2.atArcs ((req l).arcsAt (ℓ i) p)).Home (ℓ i)
      ((ass l).1.direct (ℓ i) (atLanding p)) ((ass l).1.direct (ℓ i) (atLanding p))}
  dsimp only at diagonal measurement reset target arena
  have fixed (l : p.tree.Code) : ∀ᵂ M, ∀ i : ★ℕ, test retained i →
      ∀ ν : ★(A i), ☆((w i ν l (band i) (pick l i)).y = (⬡(☆(ρ i))).y) := by
    eventually M =>
    intro i hi ν
    unfold test at hi
    transfer +merge [hi]
    exact same i hi _ _
  have commonAt := Filter.eventually_all.mpr fixed
  have use : ∀ᵂ M, ∀ [BandRules M] (i : ★ℕ),
      let k := Active.value u i
      let β := Active.Stage.sample σ i
      let depth := Active.Stage.sample C i
      test retained i →
      IntervalOK k ☆(J.α) ☆(1 - J.δ) ☆(1 - J.δ / 2) →
      k = ☆((sch.scale i ^ 2 : ℕ) : ℝ) →
      β ∈ Set.Icc ☆(1 - J.δ) ☆(1 - J.δ / 2) →
      Limited depth → 1 ≤ depth → 2 * ((c + 3 : ℕ) : ★ℝ) ≤ depth →
      ((c + 3 : ℕ) : ★ℝ) ≤ ☆(C' i) →
      ☆((ℓ i).S true) = k ^ β → ☆((ℓ i).S false) = depth * k →
      OrientationData.ComesFromEngine (Q.arenaAt i) →
      ∀ m : GridSystem k (Q.arenaAt i) c, m.W = Q.sheetAt W' i → m.Generic β →
      (∀ j, Grid.In b.radius j → m.Sound (I := Unit) (cellAt (Q.sheetAt G.sheet i) j) (m.node j)) →
      test event i ∧ test reads i := by
    eventually M =>
    intro _ i k β depth hi interval height beta small one tall inner sample cusp warm m rawSheet
      generic sound
    have := ‡indexWorld
    have := ‡BaseArith.event
    have := ‡AutWorld.event
    have := ‡TwoAdic.event
    have := ‡(Ix.finite_fixed s.root.n)
    let _ : Fintype (ScalarCopy.Labels.columns s.root.n).E := Fintype.ofFinite (Ix.E ☆(s.root.n))
    obtain ⟨j₀, hj₀⟩ := ‡(Coordinates.fixed s.root.n)
    obtain ⟨S, v₀, hk, hb₀, hb₁, hC, run, ⟨p₀⟩, _, low⟩ := ‡stages interval small one
    have hβ : β ∈ Set.Icc S.b₀ S.b₁ := by rw [hb₀, hb₁]; exact beta
    have h₁ : Huge ☆((ℓ i).S true) := by
      rw [sample, ← hk]
      exact run.good.k.rpow_of_st (run.good.beta_pos hβ)
    have h₂ : Huge ☆((ℓ i).S false) := by
      rw [cusp]
      exact m.huge_k.of_le (le_mul_of_one_le_left m.huge_k.nonneg one)
    refine ⟨?_, ‡diagonal i hi h₁ h₂⟩
    have openAt : ☆(Z.X.H.loc (⬡(✧a : Head ☆Z)) r ≠ 0) := by
      transfer
      exact ha
    obtain ⟨x₀, _, issue⟩ := ‡measurement ✧a openAt
    obtain ⟨mark, ψ, _, _, _, _, _, ref⟩ := issue run
    obtain ⟨jump, seed, _, _, placed⟩ := ref Set.univ (fun j _ => low j)
    let centre : Unit → ★(EmbeddingReturn E.1) := fun _ => ☆(ρ i)
    have mem : ∀ l, ☆((⬡(centre l)).y ∈ W) := by
      intro l
      unfold centre
      unfold test at hi
      transfer +merge [hi]
      exact inside i hi
    have common : ∀ l (ν : ★(A i)), ☆((w i ν l (band i) (pick l i)).y = (⬡(centre ())).y) := by
      exact fun l => ‡commonAt l i hi
    have act := placed (a₀ := c) (β := β) centre mem (fun _ => p₀) (fun _ => Set.mem_univ _) () i hi rfl
    obtain ⟨m', sheet, raw', gen, name, sounds⟩ := ‡arena i m rawSheet generic sound
    obtain ⟨hF, hG, hw, tw, rel, mirrored, eq⟩ := ‡reset i hi j₀ hj₀
    have endpt := ‡target i sheet name _ _ _ _ _ rel eq
    have engine : OrientationData.ComesFromEngine ☆(O₀ i) := by
      rw [‡(arena_star Q) i]
      exact warm
    rw [hk, hC] at act
    exact act m' gen hβ height raw' sample cusp tall engine common j₀ hj₀ _ _ sheet rel
      mirrored sounds hF hG hw tw hc inner endpt
  have occur := grid.pitch (fun _ => rfl) hσ wide c hc U hU hidx hz ℓ C C' D₀ retained hr pitch
  refine Filter.Eventually.and hr ?_
  rw [← hidx, Filter.eventually_and]
  change event ∈ indices hU ∧ reads ∈ indices hU
  rw [Active.Stage.mem hU, Active.Stage.mem hU]
  apply Filter.eventually_and.mp
  filter_upwards [occur, hU.eventually use] with q hq huse
  let : World := q.world
  obtain ⟨hi, _, ok, height, beta, small, one, tall, inner, sample, cusp, warm,
    m, rawSheet, generic, sound⟩ := hq
  exact huse q.i hi ok height beta small one tall inner sample cusp warm m rawSheet generic sound

set_option maxHeartbeats 400000 in
/-- Fix the issued grid and its representative property for all plans.
At a retained landing one event controls every occupied label. -/
theorem at_issued_grid
    (Q : GridInputs.Input sch) (J : Scales.Band) (v₁ : ℕ → ℕ)
    (except : Set ℝ) (hEx : except.Countable) :
    let O₀ := fun i => (Q.engine i).arena
    let len := sch.scale
    let u := fun i => len i ^ 2
    ∃ (W' : ∀ i, LocalScale (O₀ i)) (s₀ : ℝ), s₀ ∈ Active.interval J ∧ s₀ ∉ except ∧
    Q.Represents W' ∧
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
    ∀ σ : ℕ → ℝ, Tendsto σ Q.Z.U (𝓝 s₀) →
    ∀ {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) (c : ℕ), 1 ≤ c →
    ∀ (U : Ultrafilter (Active.Stage u v₁ c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ (ρ : ℕ → EmbeddingReturn E.1) (retained : Set ℕ), retained ∈ Q.Z.U.toFilter →
    ∀ {I X O : FI} {h t r₀ : ℕ} {M₀ : ℕ → Matrices s.root.n I X O h t r₀}
      (raw : ∀ i, RawBlocks (M₀ i)),
      (∀ i ∈ retained, win.Lands (ρ i) (raw i).activeMoving (raw i).dormantMoving) →
      (∀ i ∈ retained, ∀ j, (M₀ i).moving j = (wt j : ℝ) / 2) →
    ∀ (b : CentralBand) (side : WireSide s.root.n h t r₀ b) (energy : ℝ) (levels : ℕ),
      (OrientationData.margin cap : ℝ) ≤ b.reach →
      (OrientationData.margin b.radius : ℝ) ≤ b.reach → b.radius + 1 ≤ N →
      b.twist = 200 * (r₀ : ℝ) + energy - r₀ →
    let Z₀ := systems s.root.n h t r₀ I X O
    ∀ {H : ℕ → Ranks.Hodge h t r₀} (hodge : ∀ i, HodgeData Z₀.shape (H i))
      (D : ℕ → Display Z₀.shape) (x : ℕ → Smooth s.root.n.α),
    let L := fun i => LongBlocks.ofRaw (hodge i) energy (raw i)
    (∀ i ∈ retained, FullLift.bounded b.radius (L i) (D i)) →
    ∀ {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
      (w : ∀ i, A i → ∀ a (K : Region), R a K.len → EmbeddingReturn E.1)
      (pick : ∀ a i, R a (b.preimage (len i)).len)
      (C C' : ℕ → ℝ) (D₀ ε κ : ℝ),
    0 < ε → 0 < κ →
    (∀ᶠ i in Q.Z.U.toFilter,
      (ℓ i).S = Transport.GridEstimates.pitch (u i) (C i) (σ i) ∧
      2 * ((c + 3 : ℕ) : ℝ) ≤ C i ∧ C i ≤ D₀ ∧ ((c + 3 : ℕ) : ℝ) ≤ C' i) →
    let band := fun i => b.preimage (len i)
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) a K j => atLanding (w i ν a K j)
    let g := Requests.table (B := B) p s.allowed ℓ land (fun a => (ass a).1)
    let marks := fun i (j : ℤ) => W' i (j, -j)
    let Pt : ∀ i, O₀ i (Band.regionWire (b.band (len i)) s.root.n).X :=
      fun i => movingTarget (side.family I X O) levels Q b.radius G.sheet u σ i (L i)
        (renameP (b.band (len i)) (x i).moveZ⁻¹)
    (∀ i ∈ retained, ∀ ν a, (w i ν a (band i) (pick a i)).y = (ρ i).y) →
    ∀ᶠ i in Q.Z.U.toFilter,
      i ∈ retained ∧
      i ∈ admits p.tree.recipe (fun i a => (seats a).page i) b len s.root.n marks g ℓ C' ε κ Pt ∧
      ∀ ν a, let y := w i ν a (band i) (pick a i)
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i) y)).Home (ℓ i)
          ((ass a).1.direct (ℓ i) (atLanding y)) ((ass a).1.direct (ℓ i) (atLanding y)) := by
  intro O₀ len u
  obtain ⟨W', s₀, hs, away, rep, grids⟩ := Q.exists_issued_grid (u := u) (v := v₁)
    (fun _ => rfl) J hEx
  refine ⟨W', s₀, hs, away, rep, ?_⟩
  intro K Z D₁ d E N₁ B s ι _ π onto W hW win window spec wt cap mref f r T home live p req ass
    σ hσ N vr G
  have hg : G.OnGrid u v₁ J σ W' := fun {_} => grids σ hσ G
  exact at_selected_grid.{z,v} Q J v₁ G σ (hσ.eventually (isOpen_Ioo.mem_nhds hs)) W' hg
    (B := B) s W hW win window spec wt cap mref f r T home live

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
