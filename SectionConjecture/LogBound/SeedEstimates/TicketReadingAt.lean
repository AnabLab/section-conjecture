import SectionConjecture.LogBound.SeedEstimates.FixedEmission
import SectionConjecture.LogBound.SeedEstimates.RebasedGraph
import SectionConjecture.LogBound.SeedEstimates.TicketOutput
import SectionConjecture.LogBound.SeedEstimates.SeatedDisplay

/-!
# The measured display on the issued page

Trmark 194–211 and 299–318. Start with the original arithmetic return
and the graph at the issued columns. Pull the anchor coordinates back
on the whole ticket. This operation leaves each emitted input fixed,
so that it is only the output return that acquires an inverse factor.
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

variable (Z ref : ∀ t, a.TicketDiagram (band t)) (W : Param → GL a.W.α ℤ_[2])

local notation "src₀" => fun t => SourceRecipe.stdWire (band t) (data₀ t) (OrdinaryTree.recipe (tree₀))
local notation "tgt₀" => fun t => Band.regionWire (band t) a.W
local notation "pull₀" => fun t => a.ticketPull (band t) (Z t)
local notation "raw₀" => fun t => M5.FiniteDiagram.holds (a.rootGraph (band t) (reset₀ t))
local notation "issued₀" => fun t => M5.FiniteDiagram.holds (a.ticketGraph (band t) (ref t) false)

set_option maxHeartbeats 400000 in
/-- Read in the effective frames from the Betti bases to the issued
ones. The opening used by the seed and the last lifted frame are kept
through the same measurement on all the tested inputs. -/
theorem ticket_reading
    (inside : ∀ t, s.plan.readEdges (band t) false (Z t).frames = s.plan.integralWords (band t))
    (last : ∀ t, (Z t).last = dropZ (band t) a.coldEdge.cleared.val)
    (atLeaf : ∀ t c, let v := s.plan.openingAt (band t) (Z t).frames c
                     v.seed * v.arrow = reduceP (band t) ((seats c).seatShift (V t) t))
    (lift : ∀ t, reduceP (band t) (W t) = (Z t).output)
    (agree : ∀ t, a.ticketGraph (band t) (Z t) true = a.ticketGraph (band t) (ref t) false) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] {A₀ : ★ Arena} {t : Temp}
      {π : ★ Param} {D : Wire} {k β : ★ℝ} {n : ℕ} {N₀ : ℕ → ℕ}
      {b : RegisterModel (sLog k) A₀ t} {m : Measure k β n N₀ b.toValuedLattice}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I] {L : Type}
      {X : L → Case I} {G : L → GL I (★ℚ_[2])}
      {out : ★(BlockStates (cols I₀) R₀ A₀) → D.Register A₀}
      (δ : Hom D D) (u : iGL ℤ_[2] I) (P₀ : ★(GL a.W.α ℤ_[2]))
      (α : L → ★(BlockStates (cols I₀) R₀ A₀)),
      Emits (page₀) π t.width out →
      ☆((⟨⬡(ixOf I), u⟩ : Σ i : FI, GL i.α ℤ_[2]) = ⟨a.W, P₀⟩) →
      ☆(HEq δ (M5.FrameReset.wireChange (changeAt U V π) (page₀ π))) →
      ReadsGraph (b := b) m (cut band π) δ (asGL ℤ_[2] I u) 1
        (X := ☆(src₀ π)) (Y := ☆(tgt₀ π)) ☆(raw₀ π) (fun l => out (α l)) X G →
      ∃ v : iGL ℤ_[2] I,
        ☆((⟨⬡(ixOf I), v⟩ : Σ i : FI, GL i.α ℤ_[2]) = ⟨a.W, P₀ * (W π)⁻¹⟩) ∧
        ReadsGraph (b := b) m (cut band π) δ (asGL ℤ_[2] I v) 1
          (X := ☆(src₀ π)) (Y := ☆(tgt₀ π)) ☆(issued₀ π) (fun l => out (α l)) X G := by
  have move (t : Param) : ∀ x y, (issued₀ t) x y ↔
      (raw₀ t) ((pull₀ t) x) (cop (reduceP (band t) (W t))⁻¹.val y) := by
    have step := a.ticket_along_root (band t) (Z t) (fun c => (seats c).seatShift (V t) t)
      (inside t) (last t) (atLeaf t)
    rw [agree t, ← lift t] at step
    exact step
  have keep := BlockPage.preserves_live (page₀) (pull₀)
    (fun t => a.ticket_preserves seats t (Z t))
  eventually M =>
  intro _ _ A₀ t π D k β n N₀ b m I _ _ _ L X G out δ u P₀ α emit hu reset read
  obtain ⟨v, Y, hv, eq, ht⟩ :=
    ‡(Coordinates.ticket_output a.W) (cut band π) u P₀ ☆(W π) hu
  obtain ⟨F₀, hf, onto, comm, fixed⟩ :=
    ‡keep ☆(changeAt U V π) δ b emit (by transfer +merge [reset]; exact reset)
  refine ⟨v, ?_, ?_⟩
  · transfer +merge [hv]
    exact hv
  rw [eq]
  refine ‡ReadsGraph.rebase (F := F₀) (W := Y) (f := ☆(pull₀ π))
    (h := ☆(cop (reduceP (band π) (W π))⁻¹.val)) read ?_ ?_ ?_ onto comm
    (fun l => fixed (α l))
  · transfer +merge
    exact move _
  · unfold SameHom
    transfer +merge [hf]
    exact hf
  · unfold SameHom cut at ht ⊢
    transfer +merge [ht]
    exact ht

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
