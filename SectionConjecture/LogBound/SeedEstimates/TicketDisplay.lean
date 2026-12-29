import SectionConjecture.LogBound.SeedEstimates.TicketReadingAt
import SectionConjecture.LogBound.SeedEstimates.StillGraph

/-!
# The reference graph at a measured ticket

Trmark 299–318, 372–378. Retain the issued graph on the given
seats and remove the spin of the still target. The remaining output
is the arithmetic turn at the expansion point times the inverse of
the final frame change.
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

variable (tkt ref : ∀ t, a.TicketDiagram (band t)) (post : Param → GL a.W.α ℤ_[2])

set_option maxHeartbeats 400000 in
/-- For the fixed allocation, use the lifts of the effective changes
at both ends of every arrow. Only the probe needs the output action. -/
theorem issued_display
    (inside : ∀ t, s.plan.readEdges (band t) false (tkt t).frames = s.plan.integralWords (band t))
    (last : ∀ t, (tkt t).last = dropZ (band t) a.coldEdge.cleared.val)
    (atLeaf : ∀ t c, let v := s.plan.openingAt (band t) (tkt t).frames c
                     v.seed * v.arrow = reduceP (band t) ((seats c).seatShift (V t) t))
    (lift : ∀ t, reduceP (band t) (post t) = (tkt t).output)
    (agree : ∀ t, a.ticketGraph (band t) (tkt t) true = a.ticketGraph (band t) (ref t) false) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {stage : Stage E.1.A (EmbeddingReturn E.1) S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation stage.realizes (tree₀) X A D),
      List.Forall₂ stage.sameArrow a.cold.plan.arrows (evaluatedArrows ev) →
      X.Still → ∀ q : ★(EmbeddingReturn E.1),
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

      let states₀ (k : L) : Case I :=
        ⟨Φ (tree₀).top c X A D (ph k).s, quiescent (Z (tree₀).top c X), D (pk c)⟩
      let lw := fun i => LeafSeat.wire (cut band π) (index₀ i)
      let W := (tree₀).recipe.wire (cut band π) lw
      ∃ (out : ★(BlockStates (cols I₀) R₀ A₀) → W.Register A₀)
        (e : a.W.α ≃ I) (δ : Hom W W) (u : iGL ℤ_[2] I),
        Emits (page₀) π t.width out ∧ Coordinates a.W e ∧
        (∀ k, (states₀ k).Good S.k) ∧
        ☆((⟨⬡(ixOf I), u⟩ : Σ i : FI, GL i.α ℤ_[2]) =
          ⟨a.W, a.a.markedMatrix a.b q.x q.y q.route * (post π)⁻¹⟩) ∧
        ☆(HEq δ (M5.FrameReset.wireChange (changeAt U V π) (page₀ π))) ∧
        ReadsGraph (b := o.toRegisterModel.recast t width) o.meter (cut band π) δ
          (asGL ℤ_[2] I u) 1
          (X := ☆((tree₀).recipe.stdWire (band π) (data₀ π))) (Y := ☆(Band.regionWire (band π) a.W))
          ☆((a.ticketGraph (band π) (ref π) false).holds)
          (fun k => out (song o.W (f k))) states₀ (fun _ => 1) := by
  have display := a.seated_display.{v,w} seats U V
  have ticket := a.ticket_reading seats U V tkt ref post inside last atLeaf lift agree
  eventually M =>
  intro _ _ _ S stage Ctr I _ _ _ X A D ev arrows still q sector pk Φ Z n j laws edges costs bounds
    hj A₀ t β depth o width π lo warm wide op c w L ph f notes states₀ lw W
  obtain ⟨out, e, δ, u, emit, he, co, turn, reset, root⟩ :=
    ‡display ev arrows q sector pk Φ Z laws edges costs bounds hj o width π lo warm wide op c w ph f notes
  obtain ⟨good, read⟩ := ReadsGraph.still (c := c) (ph := ph) (w := w) root co still
  obtain ⟨v, hv, delivery⟩ := ‡ticket (π := π) δ u ☆(a.a.markedMatrix a.b q.x q.y q.route)
    (fun k => song o.W (f k)) emit (by transfer +merge [turn]; exact turn) reset read
  refine ⟨out, e, δ, v, emit, he, good, ?_, reset, delivery⟩
  transfer +merge [hv]
  exact hv

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
