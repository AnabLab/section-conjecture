import SectionConjecture.LogBound.SeedEstimates.WalkAt
import SectionConjecture.LogBound.SeedEstimates.LandingAssembly
import SectionConjecture.LogBound.SeedEstimates.VertexPlays
import SectionConjecture.LogBound.SeedEstimates.CentreMeasure

/-!
# Reading the displaced walk in the original vertex frame

The diagonal node changes the grading and the move only. Its frame
index, including the identification with its internal index, stays fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree
open scoped LaurentSeries

universe v w

variable {P : Type} {n : FI} (B : P → ℂ → ModuleFlag ℂ n)

/-- In the frame of the unchanged reference, compare the two witnesses
for the same walk. Eliminate the node equality before comparing the flags. -/
theorem WalkAt.ident :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {C : Type v} {A : Type w} (ν : FuelNode S Unit) (G : GL ν.J (★ℂ))
      (D : Requests.SamplesAt S A) (Φ : NodeFrames S C) (c : C) (p : ★P) (z : ★ℂ),
      D.ν = diagonalNode ν G → WalkAt B p z (D.flag () z) →
      ∀ H : iFlt ℂ ν.J,
        ☆((⟨⬡(ixOf ν.J), H⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨n, B ⬡p z⟩) →
        Φ c ν.Y ν.G ν.E z = asFlt ℂ ν.J H →
        HEq (Φ c ν.Y ν.G ν.E z) (D.flag () z) := by
  eventually M =>
  intro _ _ _ S C A ν G D Φ c p z nodes walk H read flag
  have same (μ : FuelNode S Unit) (F : ModuleFlag (★ℂ) μ.J)
      (h : μ = diagonalNode ν G) (e : WalkAt B p z F) :
      HEq (Φ c ν.Y ν.G ν.E z) F := by
    subst μ
    exact heq_of_eq (flag.trans (‡(WalkAt.same (n := n) B) H e read).symm)
  exact same D.ν (D.flag () z) nodes walk

variable {R : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {Y : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}

/-- At a single fuel address the active flag is read using the reference
arguments of the vertex frame, even when the centre grading has changed. -/
theorem WalkAt.of_atFuel (d : Plan φ m Y F) (l : d.Charts) (u : d.Curves)
    (x : d.tree.Code) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {s : Stage R P S} {C : Type v} {A : Type w}
      {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {L : ModuleFlag S.K⸨X⸩ I}
      {E : S.Pick → GL I (★ℝ)} {ev : Evaluation s.realizes d.tree X L E}
      {Φ : d.tree.VertexFrames S C} {y : C → ★P}, d.atFuel l u y ev Φ →
      ∀ (ν : FuelNode S Unit) (G : GL ν.J (★ℂ)) (D : Requests.SamplesAt S A)
        (c : C) (p : ★P) (z : ★ℂ), z ≠ 0 →
      ev.node x = ({ ν with tag := x } : FuelNode S d.tree.Code) →
      D.ν = diagonalNode ν G →
      ☆(d.fuelRead l u x ⬡(y c) z = (⟨n, B ⬡p z⟩ : Σ k : FI, ModuleFlag ℂ k)) →
      WalkAt B p z (D.flag () z) →
      HEq (Φ (d.tree.leafVertex x) c ν.Y ν.G ν.E z) (D.flag () z) := by
  eventually M =>
  intro _ _ _ S s C A I _ _ _ X L E ev Φ y fuel ν G D c p z hz ref nodes eq walk
  have read := fuel x c z hz
  unfold leafFlags at read
  rw [ref] at read
  obtain ⟨H, h, e⟩ := read
  refine ‡(WalkAt.ident (n := n) B) ν G D (Φ (d.tree.leafVertex x)) c p z nodes walk H ?_ e
  transfer +merge [h, eq]
  exact h.trans eq

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
