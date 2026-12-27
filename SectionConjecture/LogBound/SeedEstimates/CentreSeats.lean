import SectionConjecture.LogBound.SeedEstimates.CentreMeasure
import SectionConjecture.LogBound.SeedEstimates.EmitsSource

/-!
# Seat the displaced readings on the prescribed page

The index of each sampled register comes from its occurrence in the
given evaluation. Keep the original turn-zero reset when reading the
active flag against the displaced dormant flag.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows LeafSeat
open scoped LaurentSeries Alphabet

universe u v w

variable {System : Type u} [Tangent.Current] {T : OrdinaryTree System}
    {B : Type} {I₀ : B → FI} {R : B → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} (seats : Allocation T I₀ R band)

/-- Use the two original registers for both comparisons at each leaf. -/
theorem centre_seated :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {realizes : Realizes S System} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation realizes T X A D)
      (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (Z : T.CentreMatrices S Ctr)
      {n q : ℕ}, ev.VertexCosts pk Φ n → ev.CentreBounds Z n → q ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R)),
      (∀ i j, ∃ g, NoteAt pk (diagonalNode (ev.node i) (Z (T.leafVertex i) c (ev.node i).Y))
        (fun y => Φ (T.leafVertex i) y (ev.node i).Y (ev.node i).G (ev.node i).E)
        depth q c w (ph j) (placed (ev.node_spec i).2.1 (seats i) π (f j)) g) →
      let ls (ν : FuelNode S T.Code) := (seats ν.tag).source (a := a) π t
      (∀ i, Emits (seats i).page π t.width (ls (ev.node i))) ∧
      ∀ i, centreReads pk (Φ (T.leafVertex i)) (Z (T.leafVertex i))
        (o.toRegisterModel.recast t width) o.meter (cut band π) c w ph
        (fun j => ls (ev.node i) (song o.W (f j))) (ev.node i).Y (ev.node i).G (ev.node i).E := by
  have emit := fun i => (seats i).emitsSource
  unfold EmitsSource at emit
  have allE := Filter.eventually_all.mpr emit
  have allR := Filter.eventually_all.mpr fun i => (seats i).transfer_reads
  eventually M =>
  intro _ _ _ S realizes Ctr I _ _ _ X A D ev pk Φ Z n q costs bounds hq a t β depth o width π
    lo warm wide c w L ph f notes ls
  refine ⟨fun i => ‡allE i π t lo, ?_⟩
  intro i
  obtain ⟨_, _, solid, _⟩ := (ev.node_spec i).2.2.2
  have := o.giant
  have reads := ‡NoteAt.centre_reads (ν := ev.node i) (Φ := Φ (T.leafVertex i))
    (Z := Z (T.leafVertex i)) hq (bounds.leaf_costs costs i) o width lo warm wide c w ph
    _ (bettiNode_of_solid solid.toSolid (pk c)) (notes i)
  exact ‡allR i (ev.node_spec i).2.1 π o.W f reads

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
