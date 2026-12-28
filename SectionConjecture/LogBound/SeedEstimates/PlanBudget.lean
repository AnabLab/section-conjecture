import SectionConjecture.LogBound.SeedEstimates.FuelMeasured
import SectionConjecture.LogBound.SeedEstimates.IssuedSector

/-!
# The margin of the whole tree before the choice of bands

The same bound serves every family of emitted leaf pages. It depends
on the evaluation with its comparison frames and the simultaneous
family of centres. The final displayed case can use its own margin.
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

/-- The raw measurement at a given threshold, without a prescribed page. -/
def Plan.budget (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
    {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
    (pk : Ctr → S.Pick) (y : Ctr → ★P) (n : ℕ) : Prop :=
  ∀ {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
    (b : RegisterModel (sLog S.k) a t) (μ : Measure S.k β v N b.toValuedLattice) (K : Band),
    Wide S.k (N n) K →
    ∀ (c : Ctr) (wβ : β ∈ Set.Icc S.b₀ S.b₁) {L : Type}
      (ph : L → S.Phase β) (lw : FuelNode S d.tree.Code → Wire)
      (x : ∀ ν, L → (lw ν).Register a),
    (∀ i, d.fuelMeasured l u i (ev.node i) (y c) (pk c) b μ K wβ ph (x (ev.node i))) →
    d.rootMeasured l u (y c) (pk c) X D b μ K ph
      (fun j => (d.tree.recipe.map ev.node).src a t K lw (fun ν => x ν j))

/-- Use the prescribed exponent at every vertex. In particular it can have
been reserved in the ordinary cuts before the comparison world was chosen. -/
theorem Plan.budget.of_costs (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k], Limited S.C → 0 ≤ S.C →
      ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P) (Φ : d.tree.VertexFrames S Ctr) {n : ℕ},
      X.Still → ev.VertexLaws pk Φ → d.plays l u y X A D (Φ d.tree.top) →
      d.atFuel l u y ev Φ → ev.VertexCosts pk Φ n → d.budget l u ev pk y n := by
  eventually M =>
  intro _ _ _ _ S _ hc pos s I _ _ _ X A D ev Ctr pk y Φ n fixed laws play fuel costs
    a t β v N b μ K wide c wβ L ph lw x reads
  have sector : ∀ {β} (x : S.Phase β), Holds (Poly S.k) x.sector :=
    fun x => ‡Displaced.sector_poly Giant.huge hc pos x
  obtain ⟨cost, read⟩ := ev.vertex_reads_at sector pk Φ laws costs
  have out := read b μ K wide c wβ ph ev.node lw x fun i =>
    fuel.framed (‡(d.fuel_unique l u)) i (reads i)
  rw [← d.tree.recipe_map] at out
  exact play.measured fixed cost out

variable {W : Set P}

/-- The bound is simultaneous in the grid, the band and the songs. -/
theorem Plan.installs.budget (h : d.installs.{v} l u W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} [Giant S.k], Limited S.C → 0 ≤ S.C →
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → ∀ {s : Stage R P S}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (pk : Ctr → S.Pick) (y : Ctr → ★P),
      X.Still → (∀ c, ☆(⬡(y c) ∈ W)) → List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
      ∃ Q, ∀ n, Q ≤ n → d.budget l u ev pk y n := by
  unfold Plan.installs at h
  eventually M =>
  intro _ _ _ _ S _ hc pos big s I _ _ _ X A D ev Ctr pk y fixed hy arrows
  obtain ⟨Φ, laws, play, fuel⟩ := ‡h ev y big hy arrows
  obtain ⟨Q, run⟩ := ev.vertex_costs pk Φ (laws pk)
  exact ⟨Q, fun n hn => ‡(Plan.budget.of_costs d l u) hc pos ev pk y Φ fixed (laws pk)
    play fuel (run n hn).2⟩

variable {B₀ : Type} {Ib : B₀ → Type} {Rb : B₀ → ℕ → Type}
    {Param : Type w} [Core.Fits.{w}]


/-- Specialize the uniform threshold to a family of issued pages. The
ordinary pages may be indexed by both the available width and the stage. -/
theorem Plan.budget.page (band : Param → Region)
    {sh : d.tree.Code → BlockShape} {data : d.tree.Code → Param → PairedData}
    (p : ∀ i π, BlockPage Ib Rb (sh i) (data i π)) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {s : Stage R P S} {Ctr : Type v}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (ev : Evaluation s.realizes d.tree X A D)
      (pk : Ctr → S.Pick) (y : Ctr → ★P) {m : ℕ}, d.budget l u ev pk y m →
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
      d.rootMeasured l u (y c) (pk c) X D b μ K ph (fun j => x (song j)) := by
  eventually M =>
  intro _ _ _ S s Ctr I _ _ _ X A D ev pk y m budget a t β v N b μ π K lo hK wide
    c wβ L ph song lw ls emits leaves
  have src := ‡(d.tree.recipe.src_emits band p) lo rfl hK ev.node lw ls
    ((d.tree.recipe_all_iff _).mpr emits)
  exact ⟨_, src, budget b μ K wide c wβ ph lw (fun ν j => ls ν (song j)) leaves⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
