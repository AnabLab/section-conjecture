import SectionConjecture.LogBound.SeedEstimates.HeldGrid
import SectionConjecture.LogBound.PriceChange.ScheduledBranch

/-!
# The two held landings with a finite set of changes of origin

A label can depend on the lift and the index. Intersect the finitely
many window events before looking up that label. Both sides still
measure the original pair of long blocks, at one pitch and one depth.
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

open PriceChange.RoleSlots

set_option maxHeartbeats 400000 in
/-- Intersect the events for both actual displays. The first hypothesis on
the table is the conclusion of the selection lemma for the same nomination.
The occupied marks include the chosen continuation. -/
theorem at_both_held_landings
    (Q : GridInputs.Input sch) (J : Scales.Band) (v₁ : ℕ → ℕ)
    {N : ℕ} {vr : Grid.Rates} (G : GridInputs.Layer Q N vr)
    (σ : ℕ → ℝ) (hσ : ∀ᶠ i in Q.Z.U.toFilter, σ i ∈ Active.interval J)
    (W' : ∀ i, LocalScale (Q.engine i).arena)
    (grid : G.OnGrid (fun i => sch.scale i ^ 2) v₁ J σ W') :
    let len := sch.scale
    let u := fun i => len i ^ 2
    ∀ {K : IntermediateField ℚ ℂ} {Z : SystemData}
      {D₁ : Desk K} {d E : Subtype (principal D₁)} {N₁ : Generators d} {B : Tests N₁}
      (s : LivePlan (admissible d B.selection) E)
      {ι : Type} [Finite ι] {π : MvPolynomial ι ℚ →+* E.1.A} {onto : Function.Surjective π}
      (W : Set E.1.Mark) (_hW : IsCompact W)
      {Tag : Type} (tags : Set Tag) (_finite : tags.Finite)
      (win : Bool → Tag → (s.table π onto).Window s.plan)
      (_window : ∀ e z, z ∈ tags → (win e z).W = {v | v.y ∈ W})
      (_spec : ∀ e z, z ∈ tags → (win e z).Specializes)
      (wt : s.root.n.α → ℤ) (cap mref : ℕ) (f : Pass E.1 Z.X.H)
      (r : Z.X.H.A) (T : Set E.1.A)
      (_home : HomeOn Z r)
      (_live : ∀ e z, z ∈ tags →
        HeldIssuedOn.{z,v,0} (B := B) (Z := Z) s W (win e z) wt cap mref f r T),
    let p := s.plan
    let req := requests.{z,v} (B := B) p s.allowed
    let ass := fun a => at_code.{z,v} (B := B) p s.allowed a
    ∀ c : ℕ, 1 ≤ c →
    ∀ (U : Ultrafilter (Active.Stage u v₁ c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ {Λ : ℕ → Type} [∀ i, Nonempty (Λ i)] (good : ∀ i, Set (Λ i))
      (label : ∀ i, Λ i → Tag) (ρ : Bool → ∀ i, Λ i → EmbeddingReturn E.1) (retained : Set ℕ), retained ∈ Q.Z.U.toFilter →
    ∀ {I X O : FI} {h t r₀ : ℕ}
      (tab : ∀ i, Λ i → Σ z : LiftMatrices s.root.n I X O h t r₀,
        RawBlocks z.common × RawBlocks z.arc)
      (b : CentralBand) (side : Bool → WireSide s.root.n h t r₀ b)
      (energy : ℝ) (levels : ℕ),
      (OrientationData.margin cap : ℝ) ≤ b.reach →
      (OrientationData.margin b.radius : ℝ) ≤ b.reach → b.radius + 1 ≤ N →
      b.twist = 200 * (r₀ : ℝ) + energy - r₀ →
    let Z₀ := systems s.root.n h t r₀ I X O
    ∀ (D : Bool → ∀ i, Λ i → Display Z₀.shape) (x : Bool → ∀ i, Λ i → Smooth s.root.n.α),
    (∀ i ∈ retained, ∀ l ∈ good i,
      let q := tab i l
      label i l ∈ tags ∧
      (∀ j, q.1.common.moving j = (wt j : ℝ) / 2) ∧
      (∀ j, q.1.arc.moving j = (wt j : ℝ) / 2) ∧
      FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.1) (D false i l) ∧
      FullLift.bounded b.radius (LongBlocks.ofRaw q.1.data energy q.2.2) (D true i l)) →
    ∀ (order : ∀ i, Λ i → Orders) (depth : ∀ i, Λ i → Depths)
      {ζ : ∀ i, Λ i → ℂ} (root : ∀ i l, IsPrimitiveRoot (ζ i l) (order i l).em)
      (M C' ε κ : ℝ), 0 < ε → 0 < κ → ((c + 3 : ℕ) : ℝ) ≤ C' →
    (∀ᶠ i in Q.Z.U.toFilter, 0 < u i) →
    (∀ᶠ i in Q.Z.U.toFilter, ∀ l ∈ good i, ∃ m ∈ Set.Icc (2 * ((c + 3 : ℕ) : ℝ)) M,
      (depth i l).Sm.val = m * u i) →
    ∀ {rate bound : ℝ},
    (∀ i ∈ retained, ∀ l ∈ good i, ∀ e : Bool,
      let q := tab i l
      let U := if e then q.2.2.activeMoving else q.2.1.activeMoving
      let V := if e then q.2.2.dormantMoving else q.2.1.dormantMoving
      ∃ (N₀ : Matrices s.root.n I X O h t r₀) (z : RawBlocks N₀),
        (win e (label i l)).Source (ρ e i l) N₀ ∧
        HeldMovement rate bound (depth i l).Sm.val U V z.activeMoving z.dormantMoving) →
    let ℓ := fun i l => movingBranch (order i l) (depth i l) (u i) (σ i) (root i l)
    ∀ {A : Bool → ∀ i, Λ i → Type} {R : Bool → p.tree.Code → ℕ → Type}
      (w : ∀ e i l, A e i l → ∀ a (K : Region), R e a K.len → EmbeddingReturn E.1)
      (pick : ∀ e a i, Λ i → R e a (b.preimage (len i)).len),
    let band := fun i => b.preimage (len i)
    (∀ e i, i ∈ retained → ∀ l ∈ good i, ∀ ν a,
      (w e i l ν a (band i) (pick e a i l)).y = (ρ e i l).y) →
    ∀ᶠ i in Q.Z.U.toFilter, ∀ e : Bool, i ∈ retained ∧ ∀ l ∈ good i,
      let q := tab i l
      let L := if e then LongBlocks.ofRaw q.1.data energy q.2.2
        else LongBlocks.ofRaw q.1.data energy q.2.1
      let seats := allocation p (band := fun _ => band i) (fun a _ => pick e a i l)
      let g := fun (ν : A e i l) a (K : Region) (j : R e a K.len) =>
        (ass a).1.atReturn (ℓ i l) (atLanding (w e i l ν a K j))
      let marks := fun j : ℤ => W' i (j, -j)
      let Pt := movingTarget ((side e).family I X O) levels Q b.radius G.sheet u σ i L
        (renameP (b.band (len i)) (x e i l).moveZ⁻¹)
      AdmitsAt p.tree.recipe (fun a => (seats a).page i) b (len i) s.root.n
        marks g (ℓ i l) C' ε κ Pt ∧
      ∀ ν a, let y := w e i l ν a (band i) (pick e a i l)
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i l) y)).Home (ℓ i l)
          ((ass a).1.direct (ℓ i l) (atLanding y)) ((ass a).1.direct (ℓ i l) (atLanding y)) := by
  intro len u K Z D₁ d E N₁ B s ι _ π onto W hW Tag tags finite win window spec wt cap mref
    f r T home live p req ass c hc U hU hidx hz Λ _ good label ρ retained hr I X O h t r₀
    tab b side energy levels room disp wide twist Z₀ D x chosen order depth ζ root M C' ε κ
    hε hκ hc' hu cusp rate bound realize ℓ A R w pick band same
  have pitch := scheduled_pitch Q.Z.U.toFilter good u σ c M C' order depth root hc' hu cusp
  let keep := {i | i ∈ retained ∧ 0 < u i}
  have hk : keep ∈ Q.Z.U.toFilter := Filter.Eventually.and hr hu
  let slice (z : tags) (i : ℕ) := {l | l ∈ good i ∧ label i l = z.val}
  have gather {Aim : ∀ i, Λ i → Prop}
      (cover : ∀ z : tags, ∀ᶠ i in Q.Z.U.toFilter, i ∈ keep ∧ ∀ l ∈ slice z i, Aim i l) :
      ∀ᶠ i in Q.Z.U.toFilter, i ∈ retained ∧ ∀ l ∈ good i, Aim i l := by
    letI := finite.fintype
    filter_upwards [hr, Filter.eventually_all.mpr cover] with i hi all
    refine ⟨hi, fun l hl => ?_⟩
    exact (all ⟨label i l, (chosen i hi l hl).1⟩).2 l ⟨hl, rfl⟩
  apply Filter.eventually_all.mpr
  intro e
  apply gather
  intro z
  have landed (i) (hi : i ∈ keep) (l) (hl : l ∈ slice z i) :
      let q := tab i l
      let U := if e then q.2.2.activeMoving else q.2.1.activeMoving
      let V := if e then q.2.2.dormantMoving else q.2.1.dormantMoving
      ∃ (N₀ : Matrices s.root.n I X O h t r₀) (raw : RawBlocks N₀),
        (win e z.val).Source (ρ e i l) N₀ ∧ HeldMovement rate bound
          ((depth i l).Sm.val / u i * u i) U V raw.activeMoving raw.dormantMoving := by
    have pos : 0 < (u i : ℝ) := by exact_mod_cast hi.2
    rw [div_mul_cancel₀ _ pos.ne', ← hl.2]
    exact realize i hi.1 l hl.1 e
  have test := at_each_held_landing.{z,v} Q J v₁ G σ hσ W' grid (B := B) s W hW
    (win e z.val) (window e z.val z.property) (spec e z.val z.property)
    wt cap mref f r T home (live e z.val z.property) c hc U hU hidx hz (slice z) (ρ e)
    keep hk (M₀ := fun i l => if e then (tab i l).1.arc else (tab i l).1.common)
  cases e
  · exact test (fun i l => (tab i l).2.1)
      (fun i hi l hl => (chosen i hi.1 l hl.1).2.1)
      b (side false) energy levels room disp wide twist (fun i l => (tab i l).1.data)
      (D false) (x false) (fun i hi l hl => (chosen i hi.1 l hl.1).2.2.2.1)
      (A := A false) (R := R false) ℓ (w false) (pick false)
      (fun i l => (depth i l).Sm.val / u i) (fun _ _ => C') M ε κ hε hκ
      (rate := rate) (bound := bound) landed (pitch.mono fun _ hi l hl => hi l hl.1)
      (fun i hi l hl => same false i hi.1 l hl.1)
  · exact test (fun i l => (tab i l).2.2)
      (fun i hi l hl => (chosen i hi.1 l hl.1).2.2.1)
      b (side true) energy levels room disp wide twist (fun i l => (tab i l).1.data)
      (D true) (x true) (fun i hi l hl => (chosen i hi.1 l hl.1).2.2.2.2)
      (A := A true) (R := R true) ℓ (w true) (pick true)
      (fun i l => (depth i l).Sm.val / u i) (fun _ _ => C') M ε κ hε hκ
      (rate := rate) (bound := bound) landed (pitch.mono fun _ hi l hl => hi l hl.1)
      (fun i hi l hl => same true i hi.1 l hl.1)

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
