import SectionConjecture.LogBound.SeedEstimates.OpeningColumn
import SectionConjecture.LogBound.SeedEstimates.DisplayedPlan

/-!
# Read the finite diagram on the allocated page

Trmark 298–318 and 372–378. The measurement uses the same nominated
action for all uses of one grade. Its input register is the transferred
page on every song, including every phase of the measured family.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree LeafSeat
open scoped LaurentSeries Alphabet Grid

universe v w

variable {A₀ P : Type} [CommRing A₀] [Tangent.Current] {φ : P → A₀ →+* ℂ}
    {m : FI} {Y : P → PointComparison m}
    {H : ∀ (K : Type) [Field K], (A₀ →+* K) → ModuleFlag K⸨X⸩ m} (p : Plan φ m Y H)

/-- Read the ordinary shot in the exact occurrence frame of the tree. -/
def Plan.shotAt (i : p.tree.Code) : P → PointComparison (p.tree.input i).1 :=
  cast (congrArg (fun j : FI => P → PointComparison j) (p.tree_input_index i).symm)
    (p.tree.input i).2.shot

/-- The ordered shot retains the original fuel comparison. -/
theorem Plan.shotAt_eq (i : p.tree.Code) :
    HEq (p.shotAt i) (p.tree.input i).2.shot := by
  unfold shotAt
  exact cast_heq _ _

variable {B : Type} {I₀ : B → FI} {R : B → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} (seats : Allocation p.tree I₀ R band)
    (U F : Param → ∀ b (K : Region), R b K.len → GL (I₀ b).α ℤ_[2])

local notation "index₀" => fun i => Prod.fst (OrdinaryTree.input (Plan.tree p) i)
local notation "data₀" => fun t i => pageWire (index₀ i) (band t)
local notation "pages₀" => fun t i => LeafSeat.page (seats i) t
local notation "page₀" => fun t => SourceRecipe.page (band t) (pages₀ t) (OrdinaryTree.recipe (Plan.tree p))

set_option maxHeartbeats 400000 in
/-- Supply the leaf hypotheses of the plan induction from the chosen
arithmetic openings and the actual notes at the displaced grading. -/
theorem Plan.allocated {basis : GL m.α ℚ}
    {graph : ∀ (K : Region) {Λ : Type} (data : Λ → PairedData) (node : p.tree.Code → Λ),
      (∀ i, M5.FiniteDiagram (data (node i)) (Band.regionWire K (p.tree.input i).1)) →
      M5.FiniteDiagram ((p.tree.compile node).stdWire K data) (Band.regionWire K m)}
    {test : P → P → (ℤ → GL m.α ℤ_[2]) → Prop} (read : p.readsIn.{v,w} basis graph test) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {s : Stage A₀ P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes p.tree X A D),
      List.Forall₂ s.sameArrow p.arrows (evaluatedArrows ev) →
      ∀ (l q : ★P) (u : ★(ℤ → GL m.α ℤ_[2])), ☆(test l q u) →
      (∀ {β} (h : S.Phase β), Holds (Poly S.k) h.sector) →
      ∀ (pk : Ctr → S.Pick) (Φ : p.tree.VertexFrames S Ctr) (Z : p.tree.CentreMatrices S Ctr)
        {n j : ℕ}, ev.VertexLaws pk Φ → ev.CentreEdges pk Z →
      ev.VertexCosts pk Φ n → ev.CentreBounds Z n → j ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) (cut band π) →
      (∀ i, ☆(Motion.liftTurn ((seats i).seatShift (U π) π) = (p.shotAt i q).move 0)) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R)),
      (∀ i k, ∃ g, NoteAt pk (diagonalNode (ev.node i) (Z (p.tree.leafVertex i) c (ev.node i).Y))
        (fun y => Φ (p.tree.leafVertex i) y (ev.node i).Y (ev.node i).G (ev.node i).E)
        depth j c w (ph k) (placed (ev.node_spec i).2.1 (seats i) π (f k)) g) →
      let K := cut band π
      let lw := fun i => LeafSeat.wire K (index₀ i)
      ∃ (out : ★(BlockStates (cols I₀) R a) → (p.tree.recipe.wire K lw).Register a)
        (e : m.α ≃ I), Emits (page₀) π t.width out ∧ Coordinates m e ∧
        centreCosts pk (Φ p.tree.top) (Z p.tree.top) X A D n ∧
        PlanStep (b := o.toRegisterModel.recast t width) o.meter (cut band π) e basis ☆(u 0)
          (X := ☆((p.tree.compile id).stdWire (band π) (data₀ π)))
          ☆(M5.FrameReset.wireChange (changeAt U F π) (page₀ π))
          ☆((graph (band π) (data₀ π) id (fun i => (seats i).issuedAt F π)).holds)
          (fun k => out (song o.W (f k)))
          (fun k => bettiCase (atCentre X (Z p.tree.top c X))
            (Φ p.tree.top c X A D (ph k).s) D ⟨pk c, β, w, ph k⟩)
          (fun k => X.across (pk c) (ph k).turn (pk c) 0) := by
  have page := p.tree.recipe.src_emits band (fun i => (seats i).page)
  have atSeat := Filter.eventually_all.mpr fun i =>
    (seats i).opening_column U F (p.shotAt i)
  have run := read band id (data₀)
    (fun t i => M5.FrameReset.wireChange (changeAt U F t) ((seats i).page t))
    (fun t i => (seats i).issuedAt F t)
  eventually M =>
  intro _ _ _ S s Ctr I _ _ _ X A D ev arrows l q u turns sector pk Φ Z n j laws edges
    costs bounds hj a t β depth o width π lo warm wide op c w L ph f notes K lw
  have := o.giant
  let ls := fun i => (seats i).source (a := a) π t
  obtain ⟨emit, cols⟩ := ‡(issued_seats seats) ev pk Φ Z costs bounds hj o width π
    lo warm wide c w ph f notes ☆(changeAt U F π)
  have src := ‡page lo rfl (show K = ☆(band π) from rfl) id lw ls
    ((p.tree.recipe_all_iff _).mpr emit)
  rw [SourceRecipe.map_id] at src
  have root := ‡run ev arrows l q u turns sector pk Φ laws costs Z edges bounds
    (o.toRegisterModel.recast t width) o.meter π wide c w ph lw
    (fun i k => ls i (song o.W (f k)))
  have ok := root (by
    intro i ν n₀ e V z hv hz
    obtain rfl : V = p.shotAt i := eq_of_heq (hv.trans (p.shotAt_eq i).symm)
    exact ‡atSeat i π l q e z (op i) hz (cols i e))
  obtain ⟨e, he, co, proof⟩ := ok
  refine ⟨_, e, src, he, co, ‡(PlanStep.compiled m) proof rfl ?_ ?_⟩
  · unfold SameHom
    transfer +merge
    exact heq_of_eq (p.tree.recipe.action_eq _ _ _ _ (fun _ => rfl)).symm
  · unfold cut
    transfer +merge
    rfl

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
