import SectionConjecture.LogBound.SeedEstimates.FuelMeasured
import SectionConjecture.LogBound.SeedEstimates.NoteReadings
import SectionConjecture.LogBound.SeedEstimates.EmitsSource

/-!
# The selected readings in the leaf frames of the measured diagram

Follow the occurrence in the evaluation through both children of every
sum. At each label use the specified note, with the original reference
pick. No choice of a note at an omitted phase is needed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register ValuedLattice
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree
open scoped LaurentSeries Alphabet

universe v w

variable {System : Type v}

section Vertex
variable [M : World] [Arith M] [BandRules M] [AutWorld M] [Tangent.Current]
    {S : Transport.Scale} {T : OrdinaryTree System} {realizes : Realizes S System}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    {Ctr : Type w} {pk : Ctr → S.Pick} {m : ℕ}

/-- A repeated leaf uses the bound of its own occurrence. -/
theorem leaf_costs (ev : Evaluation realizes T X A D) (Φ : T.VertexFrames S Ctr)
    (costs : ev.VertexCosts pk Φ m) (i : T.Code) :
    let ν := ev.node i
    FramedCosts pk (Φ (T.leafVertex i)) ν.Y ν.G ν.E m := by
  induction ev with
  | fuel => exact costs
  | plus _ _ left right =>
    obtain ⟨_, l, r⟩ := costs
    cases i with
    | inl x => exact left _ l x
    | inr x => exact right _ r x
  | map _ _ _ _ _ child | comap _ _ _ _ _ child | reframe _ _ child =>
    obtain ⟨_, h⟩ := costs
    exact child _ h i

end Vertex

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves}

/-- The selected notes give the measurement in the transferred ordinary
tape at this exact leaf address, including its original dyadic reset. -/
theorem Plan.atFuel.selected (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      (pk : Ctr → S.Pick) (y : Ctr → ★P) (Φ : d.tree.VertexFrames S Ctr)
      {n q : ℕ}, d.atFuel l u y ev Φ → ev.VertexCosts pk Φ n → q ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) {K : Band}, t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) K →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (i : d.tree.Code) (x : L → Scale.Sm (ixOf (ev.node i).J)),
      let ν := ev.node i
      (∀ j, ∃ g, NoteAt pk ν (d.tree.leafFlags Φ ev.node i) depth q c w (ph j) (x j) g) →
      d.fuelMeasured l u i ν (y c) (pk c) (o.toRegisterModel.recast t width)
        o.meter K w ph (fun j => (hot a t (K.line ν.J)).pack (readout o.W K (x j))) := by
  eventually M =>
  intro _ _ _ S s Ctr I _ _ _ X A D ev pk y Φ n q fuel costs hq a t β depth o width K
    lo warm wide c w L ph i x ν notes
  have co := leaf_costs ev Φ costs i
  obtain ⟨_, _, sym, _⟩ := (ev.node_spec i).2.2.2
  have reads := ‡NoteAt.reads_selected hq o width lo warm wide c w ph x notes
    (fun j => co c w (ph j)) (fun j => sym.sound.across ..)
  choose H hH e using fun j => fuel i c (ph j).s (ph j).nonzero
  refine ⟨H, hH, reads.congr fun j => ?_⟩
  unfold referenceCase
  rw [e j]

open LeafSeat

/-- Both registers at each actual occurrence. The note is the flag in
the specified grade after transport by the evaluation's frame equality. -/
theorem Plan.atFuel.seated (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    {B₀ : Type} {I₀ : B₀ → FI} {R₀ : B₀ → ℕ → Type} {Param : Type w} [Core.Fits.{w}]
    {band : Param → Region} (seats : Allocation d.tree I₀ R₀ band) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      (pk : Ctr → S.Pick) (y : Ctr → ★P) (Φ : d.tree.VertexFrames S Ctr)
      {n q : ℕ}, d.atFuel l u y ev Φ → ev.VertexCosts pk Φ n → q ≤ n →
      ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {depth : ℕ} (o : OrientationData S.k β a depth)
        (width : rig.width = t.width) (π : ★Param), t.lo = 0 → OrientationData.ComesFromEngine a →
      Wide S.k (OrientationData.margin n) (cut band π) →
      ∀ (c : Ctr) (w : β ∈ Set.Icc S.b₀ S.b₁) {L : Type} (ph : L → S.Phase β)
        (f : L → ★(HodgeState.Flags (cols I₀) R₀)),
      (∀ i j, ∃ g, NoteAt pk (ev.node i) (d.tree.leafFlags Φ ev.node i) depth q c w (ph j)
        (placed (ev.node_spec i).2.1 (seats i) π (f j)) g) →
      let ls (ν : FuelNode S d.tree.Code) := (seats ν.tag).source (a := a) π t
      (∀ i, Emits (seats i).page π t.width (ls (ev.node i))) ∧
      ∀ i, d.fuelMeasured l u i (ev.node i) (y c) (pk c) (o.toRegisterModel.recast t width)
        o.meter (cut band π) w ph (fun j => ls (ev.node i) (song o.W (f j))) := by
  have em := fun i => (seats i).emitsSource
  unfold EmitsSource at em
  have allE := Filter.eventually_all.mpr em
  have allR := Filter.eventually_all.mpr fun i => (seats i).transfer_reads
  eventually M =>
  intro _ _ _ S s Ctr I _ _ _ X A D ev pk y Φ n q fuel costs hq a t β depth o width π
    lo warm wide c w L ph f notes ls
  refine ⟨fun i => ‡allE i π t lo, ?_⟩
  intro i
  obtain ⟨H, hH, reads⟩ := ‡(Plan.atFuel.selected d l u) ev pk y Φ fuel costs hq o width lo
    warm wide c w ph i _ (notes i)
  exact ⟨H, hH, ‡allR i (ev.node_spec i).2.1 π o.W f reads⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
