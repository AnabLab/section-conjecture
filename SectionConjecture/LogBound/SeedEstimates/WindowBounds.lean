import SectionConjecture.LogBound.SeedEstimates.CentreLeafBounds
import SectionConjecture.LogBound.SeedEstimates.PlanWindows
import SectionConjecture.LogBound.SeedEstimates.LandingPrice

/-!
# Bounds for the displaced grading in the prescribed evaluation

The leaf bound uses the original request exponent, including when the
window chart has a larger cusp exponent. At every centre the marked
comparison identifies this grading with the one in the ordinary tree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization OrdinaryTree
open scoped LaurentSeries

universe z v w

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

section

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

/-- The centre grading is bounded before a sampling phase or turn is chosen. -/
theorem Assembly.centre_bounds (f : Assembly q a) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (b : ∀ i, (q.ask i).Data u measured pk L)
      {π : S.Pick} (t : ∀ i, WindowChart (b i).lift π Unit),
      Casts (f.centreGrading b t) q.exponent ∧ Both (Poly S.k) (f.centreGrading b t) := by
  induction f with
  | pair r =>
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L b π t
    exact ‡(WindowChart.costs (H := r.Y) (j := r.mark) (W := r.active) (V := r.idle)
      (L := Unit)) (b ()).lift (t ()) () (Nat.add_le_add (b ()).bound (b ()).bound)
  | unit =>
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L b π t
    exact ⟨Casts.one, Both.one⟩
  | dual _ ih =>
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L b π t
    obtain ⟨cast, bound⟩ := ‡ih b t
    exact ⟨cast.dual, bound.dual⟩
  | tensor _ _ ih jh =>
    eventually M =>
    intro _ _ _ S _ u measured Ctr pk L b π t
    obtain ⟨ca, ba⟩ := ‡ih (fun i => b (.inl i)) (fun i => t (.inl i))
    obtain ⟨cb, bb⟩ := ‡jh (fun i => b (.inr i)) (fun i => t (.inr i))
    exact ⟨ca.tensor cb, ba.tens bb⟩

end

variable {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

/-- Every displaced grading is bounded at any common exponent covering
the requests. The compact set and the references are the ones used to
read the notes, with the given ordered evaluation at all occurrences. -/
theorem window_bounds (W : Set E.1.Mark) (hW : IsCompact W) :
    let q := requests.{z,v} p h
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {s : Stage E.1.A (EmbeddingReturn E.1) S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X L D)
      {C : Type w} (y : C → ★(EmbeddingReturn E.1))
      {measured : Set S.Pick} {jump : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference s measured (jump x j))
      (π : C → S.Pick), (∀ c, π c ∈ measured) → (∀ c, ☆((⬡(y c)).y ∈ W)) →
      let input := fun x j => PairRequest.Reference.atReference.{z,v} (a x j)
      let node := fun x => ((q x).run (input x)).node x
      ev.node = node →
      ∀ (Z : p.tree.CentreMatrices S C), ev.CentreEdges π Z →
      (∀ x c, GradingAt (p.tree.input x).2.shot (y c)
        (Z (p.tree.leafVertex x) c (ev.node x).Y)) →
      ∀ m : ℕ, (Finset.univ.sup fun x => (q x).exponent) ≤ m → ev.CentreBounds Z m := by
  intro q
  have windows := charts_at.{z,v} p h W hW
  dsimp only at windows
  have unique := Filter.eventually_all.mpr fun x =>
    GradingAt.unique (p.tree.input x).2.shot
  have costs := Filter.eventually_all.mpr fun x =>
    Assembly.centre_bounds (at_code.{z,v} p h x).2
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X L D ev C y measured jump a π paid hy input node hn Z edges grad m hm
  refine ev.centreBounds_of_leaves edges ?_
  rw [hn] at grad ⊢
  intro x c
  obtain ⟨t, marked, _, _⟩ := ‡windows a (π c) (paid c) (y c) (hy c)
  have eq := ‡unique x (y c) (grad x c) (marked x)
  have le : (q x).exponent ≤ m :=
    (Finset.le_sup (f := fun x => (q x).exponent) (Finset.mem_univ x)).trans hm
  obtain ⟨cast, bound⟩ := ‡costs x (input x) (t x)
  rw [eq]
  exact ⟨cast.mono le, bound⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.Requests
