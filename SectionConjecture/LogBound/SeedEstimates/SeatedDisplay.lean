import SectionConjecture.LogBound.SeedEstimates.AllocatedPlan

/-!
# The marked reading on the issued display

Trmark 298–318 and 340–378. Read the last graph in the displayed
basis. The marked matrix comes from the expansion point. The active
flags and displaced grading are those supplied by the measurement.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree LeafSeat
open scoped LaurentSeries Alphabet Grid

universe v w

namespace DisplayColumns
attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)
    {J : Type} {I₀ : J → FI} {R₀ : J → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} (seats : Allocation a.cold.plan.tree I₀ R₀ band)
    (U V : Param → ∀ b (K : Region), R₀ b K.len → GL (I₀ b).α ℤ_[2])

local notation "tree₀" => Plan.tree a.cold.plan
local notation "index₀" => fun i => Prod.fst (OrdinaryTree.input (tree₀) i)
local notation "data₀" => fun t i => pageWire (index₀ i) (band t)
local notation "pages₀" => fun t i => LeafSeat.page (seats i) t
local notation "page₀" => fun t => SourceRecipe.page (band t) (pages₀ t) (OrdinaryTree.recipe (tree₀))
local notation "reset₀" => fun t i => Units.val (seatShift (seats i) (V t) t)

set_option maxHeartbeats 400000 in
/-- On the full family of phases retain the exact output transport and
read the relation used by the issued pattern. No new charts are chosen. -/
theorem seated_display :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {stage : Stage E.1.A (EmbeddingReturn E.1) S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation stage.realizes (tree₀) X A D),
      List.Forall₂ stage.sameArrow a.cold.plan.arrows (evaluatedArrows ev) →
      ∀ q : ★(EmbeddingReturn E.1),
      (∀ {β} (h : S.Phase β), Holds (Poly S.k) h.sector) →
      ∀ (pk : Ctr → S.Pick) (Φ : (tree₀).VertexFrames S Ctr) (Z : (tree₀).CentreMatrices S Ctr)
        {n j : ℕ}, ev.VertexLaws pk Φ → ev.CentreEdges pk Z →
      ev.VertexCosts pk Φ n → ev.CentreBounds Z n → j ≤ n →
      ∀ {A₀ : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β A₀ depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine A₀ →
      Wide S.k (OrientationData.margin n) (cut band π) →
      (∀ i, ☆(Motion.liftTurn ((seats i).seatShift (U π) π) = (a.cold.plan.shotAt i q).move 0)) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R₀)),
      (∀ i k, ∃ g, NoteAt pk (diagonalNode (ev.node i) (Z ((tree₀).leafVertex i) c (ev.node i).Y))
        (fun y => Φ ((tree₀).leafVertex i) y (ev.node i).Y (ev.node i).G (ev.node i).E)
        depth j c w (ph k) (placed (ev.node_spec i).2.1 (seats i) π (f k)) g) →
      let lw := fun i => LeafSeat.wire (cut band π) (index₀ i)
      let W := (tree₀).recipe.wire (cut band π) lw
      ∃ (out : ★(BlockStates (cols I₀) R₀ A₀) → W.Register A₀)
        (e : a.W.α ≃ I) (δ : Hom W W) (u : iGL ℤ_[2] I),
        Emits (page₀) π t.width out ∧ Coordinates a.W e ∧
        centreCosts pk (Φ (tree₀).top) (Z (tree₀).top) X A D n ∧
        ☆((⟨⬡(ixOf I), u⟩ : Σ i : FI, GL i.α ℤ_[2]) =
          ⟨a.W, a.a.markedMatrix a.b q.x q.y q.route⟩) ∧
        ☆(HEq δ (M5.FrameReset.wireChange (changeAt U V π) (page₀ π))) ∧
        ReadsGraph (b := o.toRegisterModel.recast t width) o.meter (cut band π) δ
          (asGL ℤ_[2] I u) 1
          (X := ☆((tree₀).recipe.stdWire (band π) (data₀ π))) (Y := ☆(Band.regionWire (band π) a.W))
          ☆((a.rootGraph (band π) (reset₀ π)).holds)
          (fun k => out (song o.W (f k)))
          (fun k => bettiCase (atCentre X (Z (tree₀).top c X))
            (Φ (tree₀).top c X A D (ph k).s) D ⟨pk c, β, w, ph k⟩)
          (fun k => X.across (pk c) (ph k).turn (pk c) 0) := by
  have read := a.cold.plan.allocated.{v,w} seats U V (basis := 1)
    (graph := fun L {_} data node leaf =>
      (s.plan.integralGraph L data node leaf).row (C := Band.regionWire L a.W)
        (copZ L a.coldEdge.cleared.val))
    (test := fun l q u => u 0 = a.a.markedMatrix a.b q.x q.y q.route ∧
      ∃ x, s.plan.IntegralTurns (fun _ => 1) l q x)
    a.display_reading
  eventually M =>
  intro _ _ _ S stage Ctr I _ _ _ X A D ev arrows q sector pk Φ Z n j laws edges costs bounds
    hj A₀ t β depth o width π lo warm wide op c w L ph f notes lw W
  obtain ⟨out, e, src, he, co, _, δ, u, same, turn, root⟩ := ‡read ev arrows ☆(atLanding q) q
    ☆(fun _ : ℤ => a.a.markedMatrix a.b q.x q.y q.route) (by
      transfer +merge
      exact ⟨rfl, s.integral_landing (B := B) q q rfl⟩) sector pk Φ Z laws edges costs bounds
    hj o width π lo warm wide op c w ph f notes
  refine ⟨out, e, δ, u, src, he, co, ?_, ?_, ?_⟩
  · transfer +merge [turn]
    exact turn
  · unfold SameHom at same
    transfer +merge [same]
    exact same
  · rw [show inOrder e 1 = 1 from map_one _] at root
    refine ‡ReadsGraph.identify root ?_
    transfer +merge
    rfl

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
