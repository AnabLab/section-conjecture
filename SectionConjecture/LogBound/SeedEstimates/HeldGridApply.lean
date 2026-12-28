import SectionConjecture.LogBound.SeedEstimates.HeldBoth
import SectionConjecture.LogBound.SeedEstimates.HeldMeasured

/-!
# A common grid for the measured returns

The physical readings may be supplied on a further large set of rows.
Choose the two marked returns together on this intersection. Each
occupied continuation then has the prescribed evaluation as well as
the home condition, on the same event as both moving targets.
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

universe z v

variable [Tangent.Current]

namespace LivePlan

open Filter Topology JointPlan.Centres.Restriction MarkedWires MeasuredFlags

variable {V : Flags.Survey} {sch : V.Schedule}

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

open PriceChange.RoleSlots

set_option maxHeartbeats 400000 in
/-- Use the two conclusions of `ColdCoordinates.held_measured` at the
same terminal jet. The compact set for the plan includes the origin,
while the occupied marks lie in the original set. -/
theorem at_both_measured_landings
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
      (o : E.1.Mark) (W : Set E.1.Mark) (_hW : IsCompact W)
      {Tag : Type} (tags : Set Tag) (_finite : tags.Finite)
      (win : Bool → Tag → (s.table π onto).Window s.plan)
      (_window : ∀ e z, z ∈ tags → (win e z).W = {v | v.y ∈ insert o W})
      (_spec : ∀ e z, z ∈ tags → (win e z).Specializes)
      (wt : s.root.n.α → ℤ) (cap mref : ℕ) (f : Pass E.1 Z.X.H)
      (r : Z.X.H.A) (T : Set E.1.A)
      (_home : HomeOn Z r)
      (_live : ∀ e z, z ∈ tags →
        HeldIssuedOn.{z,v,0} (B := B) (Z := Z) s (insert o W) (win e z) wt cap mref f r T),
    let p := s.plan
    let req := requests.{z,v} (B := B) p s.allowed
    let ass := fun a => at_code.{z,v} (B := B) p s.allowed a
    ∀ c : ℕ, 1 ≤ c →
    ∀ (U : Ultrafilter (Active.Stage u v₁ c))
      (hU : Tendsto Active.Stage.world U.toFilter World.good),
      indices hU = Q.Z.U → PreservesZero U Q.Z.U →
    ∀ {Λ : ℕ → Type} [∀ i, Nonempty (Λ i)] (good : ∀ i, Set (Λ i))
      (label : ∀ i, Λ i → Tag) (read : Bool → ∀ i, Λ i → E.1.A → ℂ)
      (retained : Set ℕ), retained ∈ Q.Z.U.toFilter →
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
    let ℓ := fun i l => movingBranch (order i l) (depth i l) (u i) (σ i) (root i l)
    ∀ {A : Bool → ∀ i, Λ i → Type} {R : Bool → p.tree.Code → ℕ → Type}
      (w : ∀ e i l, A e i l → ∀ a (K : Region), R e a K.len → EmbeddingReturn E.1)
      (pick : ∀ e a i, Λ i → R e a (b.preimage (len i)).len),
    let band := fun i => b.preimage (len i)
    let measured := fun i (l : Λ i) (ρ : Bool → EmbeddingReturn E.1) =>
      let q := tab i l
      ∃ (H₀ : Ranks.Hodge h t r₀) (A₀ : HodgeData Z₀.shape H₀) (j : Fin r₀)
        (pb : Location A₀ false) (pa : Location A₀ true)
        (yb ya : A₀.outputVariables.α → ℂˣ) (Yb Ya : A₀.outputVariables.α → ℂ)
        (ramp fac : A₀.outputVariables.α) (hR : 1 < r₀) (anchor : Fin h) (scale : ℂ),
        j.val + 1 = r₀ ∧
        ((ρ false).y ∈ W ∧ (∀ a, E.1.eval (ρ false).y a = read false i l a) ∧
          (win false (label i l)).HeldRegistration (A := A₀) (ρ false) q.2.1 (D false i l)
            rate bound (u i) (depth i l).Sm.val pb j yb Yb ramp fac hR anchor scale) ∧
        ((ρ true).y ∈ W ∧ (∀ a, E.1.eval (ρ true).y a = read true i l a) ∧
          (win true (label i l)).HeldRegistration (A := A₀) (ρ true) q.2.2 (D true i l)
            rate bound (u i) (depth i l).Sm.val pa j ya Ya ramp fac hR anchor scale)
    let occupied := fun i (l : Λ i) (ρ : Bool → EmbeddingReturn E.1) =>
      ∀ e ν a, (w e i l ν a (band i) (pick e a i l)).y = (ρ e).y
    (∀ᶠ i in Q.Z.U.toFilter, i ∈ retained → ∀ l ∈ good i,
      ∃ ρ, measured i l ρ ∧ occupied i l ρ) →
    ∃ ρ : ∀ i, Λ i → Bool → EmbeddingReturn E.1,
    ∀ᶠ i in Q.Z.U.toFilter, i ∈ retained ∧ ∀ l ∈ good i,
      measured i l (ρ i l) ∧ ∀ e : Bool,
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
        y.y = (ρ i l e).y ∧ y.y ∈ W ∧ (∀ z, E.1.eval y.y z = read e i l z) ∧
        ((ass a).2.atArcs ((req a).arcsAt (ℓ i l) y)).Home (ℓ i l)
          ((ass a).1.direct (ℓ i l) (atLanding y)) ((ass a).1.direct (ℓ i l) (atLanding y)) := by
  intro len u K Z D₁ d E N₁ B s ι _ π onto o W hW Tag tags finite win window spec wt cap mref
    f r T home live p req ass c hc U hU hidx hz Λ _ good label read retained hr I X O h t r₀
    tab b side energy levels room disp wide twist Z₀ D x chosen order depth ζ root M C' ε κ
    hε hκ hc' hu cusp rate bound ℓ A R w pick band measured occupied available
  let keep := {i | i ∈ retained ∧ ∀ l ∈ good i, ∃ ρ, measured i l ρ ∧ occupied i l ρ}
  have hkeep : keep ∈ Q.Z.U.toFilter := by
    filter_upwards [hr, available] with i hi h
    exact ⟨hi, h hi⟩
  have total (i : ℕ) (l : Λ i) :
      ∃ ρ, i ∈ keep → l ∈ good i → measured i l ρ ∧ occupied i l ρ := by
    by_cases h : i ∈ keep ∧ l ∈ good i
    · obtain ⟨ρ, hρ⟩ := h.1.2 l h.2
      exact ⟨ρ, fun _ _ => hρ⟩
    · exact ⟨fun _ => ⟨o, o, RingHom.id _, rfl⟩, fun hi hl => (h ⟨hi, hl⟩).elim⟩
  choose ρ reading using total
  have row (i) (hi : i ∈ keep) (l) (hl : l ∈ good i) (e : Bool) :
      (ρ i l e).y ∈ W ∧ (∀ a, E.1.eval (ρ i l e).y a = read e i l a) ∧
      let q := tab i l
      let P := if e then q.2.2.activeMoving else q.2.1.activeMoving
      let Q₀ := if e then q.2.2.dormantMoving else q.2.1.dormantMoving
      ∃ (N₀ : Matrices s.root.n I X O h t r₀) (z : RawBlocks N₀),
        (win e (label i l)).Source (ρ i l e) N₀ ∧
        HeldMovement rate bound (depth i l).Sm.val P Q₀ z.activeMoving z.dormantMoving := by
    obtain ⟨H₀, A₀, j, pb, pa, yb, ya, Yb, Ya, ramp, fac, hR, anchor, scale, _, left, right⟩ :=
      (reading i l hi hl).1
    cases e
    · exact ⟨left.1, left.2.1, left.2.2.grid⟩
    · exact ⟨right.1, right.2.1, right.2.2.grid⟩
  have both := at_both_held_landings.{z,v} Q J v₁ G σ hσ W' grid (B := B) (Z := Z) s
    (insert o W) (hW.insert o) tags finite win window spec wt cap mref f r T home live
    c hc U hU hidx hz good label (fun e i l => ρ i l e) keep hkeep tab b side energy levels
    room disp wide twist D x (fun i hi => chosen i hi.1) order depth root M C' ε κ hε hκ hc'
    hu cusp (rate := rate) (bound := bound) (fun i hi l hl e => (row i hi l hl e).2.2)
    (A := A) (R := R) w pick (fun e i hi l hl => (reading i l hi hl).2 e)
  refine ⟨ρ, ?_⟩
  filter_upwards [both] with i all
  have hi := (all false).1
  refine ⟨hi.1, fun l hl => ⟨(reading i l hi hl).1, fun e => ?_⟩⟩
  have test := (all e).2 l hl
  refine ⟨test.1, ?_⟩
  intro ν a y
  have eq : y.y = (ρ i l e).y := (reading i l hi hl).2 e ν a
  refine ⟨eq, ?_, ?_, test.2 ν a⟩
  · rw [eq]
    exact (row i hi l hl e).1
  · rw [eq]
    exact (row i hi l hl e).2.1

end LivePlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
