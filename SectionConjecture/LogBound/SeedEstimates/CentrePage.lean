import SectionConjecture.LogBound.SeedEstimates.CentreSeats
import SectionConjecture.LogBound.SeedEstimates.IssuedSector

/-!
# The prescribed page through the displaced comparison

Compile the original occurrence order once, including the turn-zero
registers. The resulting page function emits on every song and reads
the displaced root on the given sampled songs.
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

theorem centre_page :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {realizes : Realizes S System} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation realizes T X A D)
      (pk : Ctr → S.Pick) (Φ : T.VertexFrames S Ctr) (Z : T.CentreMatrices S Ctr)
      {n q : ℕ}, Limited S.C → 0 ≤ S.C →
      ev.VertexLaws pk Φ → ev.CentreEdges pk Z →
      ev.VertexCosts pk Φ n → ev.CentreBounds Z n → q ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R)),
      (∀ i j, ∃ g, NoteAt pk (diagonalNode (ev.node i) (Z (T.leafVertex i) c (ev.node i).Y))
        (fun y => Φ (T.leafVertex i) y (ev.node i).Y (ev.node i).G (ev.node i).E)
        depth q c w (ph j) (placed (ev.node_spec i).2.1 (seats i) π (f j)) g) →
      let K := cut band π
      let lw := fun ν : FuelNode S T.Code => LeafSeat.wire K (T.input ν.tag).1
      let U := (T.recipe.map ev.node).wire K lw
      ∃ x : ★(BlockStates (cols I₀) R a) → U.Register a,
        Emits (fun π => T.recipe.page (band π) fun i => (seats i).page π) π t.width x ∧
        centreReads pk (Φ T.top) (Z T.top) (o.toRegisterModel.recast t width) o.meter
          K c w ph (fun j => x (song o.W (f j))) X A D := by
  have page := T.recipe.src_emits band (fun i => (seats i).page)
  eventually M =>
  intro _ _ _ S realizes Ctr I _ _ _ X A D ev pk Φ Z n q limit pos laws edges costs bounds hq
    a t β depth o width π lo warm wide c w L ph f notes K lw U
  have := o.giant
  let ls := fun ν : FuelNode S T.Code => (seats ν.tag).source (a := a) π t
  obtain ⟨emits, leaves⟩ := ‡(centre_seated seats) ev pk Φ Z costs bounds hq o width π
    lo warm wide c w ph f notes
  have sector : ∀ {β} (x : S.Phase β), Holds (Poly S.k) x.sector :=
    fun x => ‡Displaced.sector_poly Giant.huge limit pos x
  have root := (ev.centre_reads_at sector pk Φ laws costs Z edges bounds).2
    (o.toRegisterModel.recast t width) o.meter K wide c w ph ev.node lw
    (fun ν j => ls ν (song o.W (f j))) leaves
  rw [← T.recipe_map] at root
  have src := ‡page lo rfl (show K = ☆(band π) from rfl) ev.node lw ls
    ((T.recipe_all_iff _).mpr emits)
  exact ⟨_, src, root⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.OrdinaryTree
