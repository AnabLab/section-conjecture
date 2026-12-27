import SectionConjecture.LogBound.SeedEstimates.FuelMeasured
import SectionConjecture.LogBound.SeedEstimates.IssuedSector

/-!
# The preimage page of the marked plan

The label type may include every retained lift, marking and angle at once,
with repeated phases. The same register function emits the prescribed page
on every song and reads the sampled flags at the root.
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

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves}

variable {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {Param : Type w} [Core.Fits.{w}]

/-- The output tape is read on the original page after the shifts at the leaves.
Only the root comparison is assumed still. -/
def Plan.measures (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (band : Param → Region) {sh : d.tree.Code → BlockShape}
    {data : d.tree.Code → Param → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (data i π))
    [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
    (pk : Ctr → S.Pick) (y : Ctr → ★P) : Prop :=
  ∃ Q : ℕ, ∀ m, Q ≤ m →
    ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a t) (μ : Measure S.k β v N b.toValuedLattice)
      {π : ★ Param} {K : Band}, t.lo = 0 → K = ☆(band π) → Wide S.k (N m) K →
    ∀ (c : Ctr) (wβ : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
      (ph : L → S.Phase β) (song : L → ★(BlockStates Ib Rb a))
      (lw : FuelNode S d.tree.Code → Wire)
      (ls : ∀ ν, ★(BlockStates Ib Rb a) → (lw ν).Register a),
    (∀ i, Emits (p i) π t.width (ls (ev.node i))) →
    (∀ i, d.fuelMeasured l u i (ev.node i) (y c) (pk c) b μ K wβ ph
      (fun j => ls (ev.node i) (song j))) →
    let U := (d.tree.recipe.map ev.node).wire K lw
    ∃ x : ★(BlockStates Ib Rb a) → U.Register a,
      Emits (fun π => d.tree.recipe.page (band π) fun i => p i π) π t.width x ∧
      d.rootMeasured l u (y c) (pk c) X D b μ K ph (fun j => x (song j))

variable {W : Set P} (band : Param → Region) {sh : d.tree.Code → BlockShape}
    {data : d.tree.Code → Param → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (data i π))

set_option maxHeartbeats 400000 in
/-- A single measurement, from the first fuel page through the last comparison. -/
theorem Plan.installs.measures_of_depth (h : d.installs.{v} l u W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k], Limited S.C → 0 ≤ S.C →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P),
      X.Still → (∀ c, ☆(⬡(y c) ∈ W)) → List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
      d.measures l u band p ev pk y := by
  unfold Plan.installs at h
  eventually M =>
  intro _ _ _ _ S _ hc pos big s I _ _ _ X A D ev Ctr pk y fixed hy arrows
  obtain ⟨Φ, laws, play, fuel⟩ := ‡h ev y big hy arrows
  have sector : ∀ {β} (x : S.Phase β), Holds (Poly S.k) x.sector :=
    fun x => ‡Displaced.sector_poly Giant.huge hc pos x
  obtain ⟨Q, run⟩ := ‡(d.tree.vertexCircleReads_of_sector band p) sector pk Φ ev (laws pk)
  refine ⟨Q, ?_⟩
  intro m hm a t β v N b μ π K lo hk wide c wβ L ph song lw ls emits reads
  obtain ⟨cost, read⟩ := run m hm
  obtain ⟨Kr, blocks, e, pg, r⟩ := read b μ lo hk wide c wβ ph song lw ls
    ((d.tree.recipe_all_iff _).mpr emits) ((d.tree.recipe_all_iff _).mpr
      (fun i => fuel.framed (‡(d.fuel_unique l u)) i (reads i)))
  exact ⟨CircleSeed.inputs blocks e t.width, ⟨Kr, blocks, e, pg, fun _ => rfl⟩,
    play.measured fixed cost r⟩

/-- At a good scale the required depth estimates hold throughout the window. -/
theorem Plan.installs.measures (h : d.installs.{v} l u W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale}, S.Good → ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P),
      X.Still → (∀ c, ☆(⬡(y c) ∈ W)) → List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
      d.measures l u band p ev pk y := by
  eventually M =>
  intro _ _ _ _ S hs s I _ _ _ X A D ev Ctr pk y fixed hy arrows
  have := hs.giant
  exact ‡(Plan.installs.measures_of_depth band p h) hs.C hs.C_pos.le
    (fun _ w => hs.k.rpow_of_st (hs.beta_pos w)) ev pk y fixed hy arrows

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
