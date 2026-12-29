import SectionConjecture.LogBound.SeedEstimates.MarkAllocation
import SectionConjecture.LogBound.SeedEstimates.MarkedOutput
import SectionConjecture.LogBound.SeedEstimates.TicketDisplay

/-!
# Read the issued graph on all spins of one measured mark

Trmark 299–318 and 372–378. Use the reference ticket of the issued
page and one measured mark. The arithmetic return is fixed at the
expansion point. The passive displacement is only used in the notes.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree LeafSeat
open JointPlan.DiskCentre Active
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Presentation VolumeComparison
open Seating SeedCompilation Adapter Transport.PeriodCalibration
open scoped LaurentSeries Alphabet Grid

universe v

namespace DisplayColumns
attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d₀ E : Subtype P} {N : Generators d₀} {B : Tests N}
    {s : LivePlan (admissible d₀ B.selection) E} {h d R : ℕ}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)} {Y : Panel 2 E.1 (PeriodFlags.Ix h d R)}
    {p : CentralPlan (admissible d₀ B.selection) E Y F s} (a : DisplayColumns p)
    {J : Type} {I₀ : J → FI} {R₀ : J → ℕ → Type}
    {band : ℕ → Region} (seats : Allocation a.cold.plan.tree I₀ R₀ band)
    {A₀ : ℕ → Arena} (W : ∀ i, ℤ → ComplexState (A₀ i) GridInputs.cap Unit)
    {N₀ : ℕ → Type}
    (g : ∀ i, N₀ i → ∀ b (L : Region), R₀ b L.len → ℂ → ℝ → Smooth (cols I₀ b))
    (ℓ : ℕ → PrescribedBranch ℂ)
    (U B₀ G : ∀ i, N₀ i → ∀ b (L : Region), R₀ b L.len → GL (I₀ b).α ℤ_[2])
    (tkt : ∀ i, N₀ i → a.TicketDiagram (band i)) (ref : ∀ i, a.TicketDiagram (band i))
    (post : ∀ i, N₀ i → GL a.W.α ℤ_[2])

local notation "tree₀" => Plan.tree a.cold.plan
local notation "index₀" => fun i => Prod.fst (OrdinaryTree.input (tree₀) i)
local notation "data₀" => fun t i => pageWire (index₀ i) (band t)
local notation "pages₀" => fun t i => LeafSeat.page (seats i) t
local notation "page₀" => fun t => SourceRecipe.page (band t) (pages₀ t) (OrdinaryTree.recipe (tree₀))
local notation "V₀" => fun i ν b L j => G i ν b L j * B₀ i ν b L j
local notation "shift₀" => fun i ν b L j => U i ν b L j * (V₀ i ν b L j)⁻¹

set_option maxHeartbeats 400000 in
/-- The ticket gives the source and output words of the measured
reading for the fixed program. No uniform choice of an opening over
unrelated rows is used. -/
theorem marked_spins [Nonempty (Σ k, N₀ k)]
    (readings : ∀ i ν, a.GradeTicket seats i (B₀ i ν) (G i ν) (tkt i ν) (ref i))
    (lift : ∀ i ν, reduceP (band i) (post i ν) = (tkt i ν).output) :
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
      ∀ (i : ★ℕ) (ν : ★(N₀ i)) {depth : ℕ} {β : ★ℝ}
        (m : GridSystem S.k ☆(A₀ i) depth) (hβ : m.Generic β)
        (width : rig.width = diskCap.width), M5.OnSheet W i m.W →
      OrientationData.ComesFromEngine ☆(A₀ i) →
      Wide S.k (OrientationData.margin n) (cut band i) →
      (∀ x, ☆(Motion.liftTurn ((seats x).seatShift (U i ν) i) = (a.cold.plan.shotAt x q).move 0)) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) (ph : ★Spin → S.Phase β),
      let f := fun θ : ★Spin => ☆(M5.flagsAt g ℓ i ν θ)
      (∀ x θ, ∃ z, NoteAt pk (diagonalNode (ev.node x) (Z ((tree₀).leafVertex x) c (ev.node x).Y))
        (fun y => Φ ((tree₀).leafVertex x) y (ev.node x).Y (ev.node x).G (ev.node x).E)
        depth j c w (ph θ) (placed (ev.node_spec x).2.1 (seats x) i (f θ)) z) →
      ∀ {J₀ : Type} [FrameIx J₀] [Fintype J₀] [DecidableEq J₀]
        (t : iGL ℤ_[2] J₀) (T : ★(GL a.W.α ℤ_[2])),
      ☆((⟨⬡(ixOf J₀), t⟩ : Σ l : FI, GL l.α ℤ_[2]) = ⟨a.W,T⟩) →
      ☆(reduceP (band i) (a.a.markedMatrix a.b q.x q.y q.route) =
          reduceP (band i) T * (tkt i ν).output) →
      let states₀ (θ : ★Spin) : Case I :=
        ⟨Φ (tree₀).top c X A D (ph θ).s, quiescent (Z (tree₀).top c X), D (pk c)⟩
      let K₀ := cut band i
      let arena := ☆(A₀ i)
      ∃ (D₀ : Wire) (out : ★(BlockStates (cols I₀) R₀ arena) → D₀.Register arena)
        (δ : Hom D₀ D₀) (u : iGL ℤ_[2] I) (v : iGL ℤ_[2] J₀)
        (p₀ : ★(GL a.W.α ℤ_[2])) (e : a.W.α ≃ I),
        Emits (page₀) i diskCap.width out ∧
        ☆(HEq δ (M5.FrameReset.wireChange (shift₀ i ν) (page₀ i))) ∧
        Coordinates a.W e ∧
        ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨a.W,p₀⟩) ∧
        ☆((⟨⬡(ixOf J₀), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨a.W,p₀⟩) ∧
        K₀.pMap (asGL ℤ_[2] J₀ v).val = K₀.pMap (asGL ℤ_[2] J₀ t).val ∧
        (∀ θ, (states₀ θ).Good S.k) ∧
        ReadsGraph (b := m.toRegisterModel.recast diskCap width) (Active.measure m hβ) K₀ δ
          (asGL ℤ_[2] I u) 1
          (X := ☆((tree₀).recipe.stdWire (band i) (data₀ i))) (Y := ☆(Band.regionWire (band i) a.W))
          ☆((a.ticketGraph (band i) (ref i) false).holds)
          (fun θ => out (M5.spinSong W g ℓ i (ν, θ))) states₀ (fun _ => 1) := by
  let seat : Allocation (tree₀) I₀ R₀ (fun t : Σ i, N₀ i => band t.1) :=
    fun x => (seats x).perMark N₀
  have step := fun i ν => GradeTicket.compare a seats i (B₀ i ν) (G i ν) _ _ (readings i ν)
  have display := a.issued_display.{v,0} seat (fun t => U t.1 t.2)
    (fun t => V₀ t.1 t.2) (fun t => tkt t.1 t.2) (fun t => ref t.1) (fun t => post t.1 t.2)
    (fun t => (readings t.1 t.2).edges) (fun t => (readings t.1 t.2).cold)
    (fun t => (step t.1 t.2).1) (fun t => lift t.1 t.2) (fun t => (step t.1 t.2).2)
  have allPlaced := Filter.eventually_all.mpr fun x => perMark_placed N₀ (seats x)
  have atTurn (x : (tree₀).Code) : ∀ᵂ M, ∀ (i : ★ℕ) (ν : ★(N₀ i)) (q : ★(EmbeddingReturn E.1)),
      ☆(Motion.liftTurn ((seats x).seatShift (U i ν) i) = (a.cold.plan.shotAt x q).move 0) →
      let π := markIndex N₀ i ν
      ☆(Motion.liftTurn ((seat x).seatShift (U π.1 π.2) π) = (a.cold.plan.shotAt x q).move 0) := by
    eventually M =>
    intro i ν q hx π
    unfold π markIndex
    transfer +merge [hx]
    exact hx
  have turns := Filter.eventually_all.mpr atTurn
  eventually M =>
  intro _ _ _ S stage Ctr I _ _ _ X A D ev arrows still q sector pk Φ Z n j laws edges costs bounds
    hj i ν depth β m hβ width sheet warm wide op c w ph f notes J₀ _ _ _ t T ht action states₀ K₀ arena
  let π := markIndex N₀ i ν
  let o : OrientationData S.k β ☆(A₀ i) depth := ⟨m, hβ⟩
  have hK : cut (fun t : Σ i, N₀ i => band t.1) π = K₀ := by
    unfold K₀ cut π markIndex
    transfer +merge
    rfl
  have seen := ‡display ev arrows still q sector pk Φ Z laws edges costs bounds hj o width π
    ‡diskCap_lo warm (hK.symm ▸ wide) (fun x => ‡turns x i ν q (op x)) c w ph f (fun x θ => by
        unfold seat π
        erw [‡allPlaced x (ev.node_spec x).2.1 i ν (f θ)]
        exact notes x θ)
  dsimp only at seen
  generalize SourceRecipe.wire _ _ _ = D₀ at seen
  obtain ⟨out, e, δ, u, emit, he, good, turn, reset, read⟩ := seen
  obtain ⟨v, hv, eq⟩ := ‡(Coordinates.marked_output a.W) K₀ t T
    ☆(a.a.markedMatrix a.b q.x q.y q.route) ☆(post i ν) ht (by
      unfold K₀ cut
      transfer +merge [action]
      rw [lift]
      exact action)
  refine ⟨_, out, δ, u, v, ☆(a.a.markedMatrix a.b q.x q.y q.route * (post i ν)⁻¹), e,
    ?_, ?_, he, ?_, ?_, eq, good, ?_⟩
  · obtain ⟨K, y, l, same, plays⟩ := emit
    refine ⟨K, y, l, ?_, plays⟩
    unfold IsPage at same ⊢
    unfold π markIndex at same
    transfer +merge [same]
    exact same
  · unfold π markIndex at reset
    transfer +merge [reset]
    exact reset
  · unfold π markIndex at turn
    transfer +merge [turn]
    exact turn
  · transfer +merge [hv]
    exact hv
  · have songEq : (fun θ => M5.spinSong W g ℓ i (ν, θ)) = fun θ =>
        song (I := I₀) (R := R₀) o.W (f θ) :=
      funext fun θ => ‡(M5.spinSong_on_sheet W g ℓ) i m.W sheet (ν, θ)
    have spins := congrArg (fun l : ★Spin → ★(BlockStates (cols I₀) R₀ arena) =>
      fun θ => out (l θ)) songEq
    erw [spins]
    rw [hK] at read
    obtain ⟨R, ⟨b, known, rel⟩, plays⟩ := read
    refine ⟨R, ⟨b, ?_, rel⟩, plays⟩
    unfold π markIndex at known
    transfer +merge [known]
    exact known

end DisplayColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
