import SectionConjecture.LogBound.SeedEstimates.VertexPlays
import SectionConjecture.LogBound.SeedEstimates.ActiveFits

/-!
# Supply one vertex of the marked tree, uniformly in the sampling phase
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard Grid Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open OrdinaryTree
open NodeFrame
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

variable {d : Plan φ m B F} {l : d.Charts} {u : d.Curves} {W : Set P}

/-- The vertex at its specified address is read at every displaced centre.
Its one cost bound precedes the centre and the sampling phase. -/
theorem Plan.atVertex.install {g : Grading m} (est : d.atVertex l g u W) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] {S : Transport.Scale} [Giant S.k]
      {s : Stage R P S} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I}
      {D : S.Pick → GL I (★ℝ)} (_ev : Evaluation s.realizes d.tree X A D)
      {Ctr : Type v} (y : Ctr → ★P),
      (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → (∀ c, ☆(⬡(y c) ∈ W)) →
      ∃ Φ : NodeFrames S Ctr, d.plays l u y X A D Φ ∧ ∀ pk, ∃ b, FramedCosts pk Φ X A D b := by
  eventually M =>
  intro _ _ _ S _ s I _ _ _ X A D ev Ctr y large hy
  have index := ev.root_eq (‡(standardSums d.tree))
  rw [d.tree_root] at index
  choose H hH using fun c z => (‡(d.exists_read l u) index (y c) z).exists
  let Φ : NodeFrames S Ctr := atIndex (fun c z => asFlt ℂ I (H c z))
  have played : d.plays l u y X A D Φ := by
    intro c z _
    refine ⟨H c z, hH c z, ?_⟩
    simp [Φ, atIndex]
  refine ⟨Φ, played, fun pk => ev.framedCosts_of_fits pk Φ (b := g.activeBound) ?_⟩
  intro c β w t
  obtain ⟨Q, hQ, eq⟩ := played c t.s t.nonzero
  rw [eq]
  exact ‡(est.sample_fits) (y c) t.s Q (hy c) (large β w) t.radius hQ

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
