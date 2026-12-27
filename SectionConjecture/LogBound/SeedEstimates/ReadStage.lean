import SectionConjecture.LogBound.SeedEstimates.SampleArrows

/-!
# The single reading of a vertex in a realized frame

The flag at a vertex is read from the chosen marked family itself.
The finite order of this frame determines the reading, independently
of any minor selected on the way into or out of the vertex.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape pairTape)
open ScalarCopy.Labels (columns)
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- The stage flag has the very same indices and entries as this plan reading. -/
def Plan.isRead (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    [M : World] (y : ★P) (z : ★ℂ) {I : Type} [FrameIx I] (A : iFlt ℂ I) : Prop :=
  ☆((⟨⬡(ixOf I), A⟩ : Σ k : FI, ModuleFlag ℂ k) = ⟨m, d.read l u y z⟩)

theorem Plan.exists_read (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) :
    ∀ᵂ M, ∀ {I : Type} [FrameIx I], ixOf I = ☆m →
      ∀ (y : ★P) (z : ★ℂ), ∃! A : iFlt ℂ I, d.isRead l u y z A := by
  eventually M =>
  intro I _ h y z
  unfold isRead
  transfer +merge [h]
  subst_vars
  exact ⟨_, rfl, fun A hA => eq_of_heq (Sigma.mk.inj hA).2⟩

/-- An ordered direct sum reads the two children at the same mark and parameter. -/
theorem Plan.isRead.plus (a : Plan φ m B F) (b : Plan φ n C G)
    (l : a.Charts) (r : b.Charts) (u : a.Curves) (v : b.Curves) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]
      (y : ★P) (z : ★ℂ) (A : iFlt ℂ I) (D : iFlt ℂ J) (E : iFlt ℂ (I ⊕ J)),
      a.isRead l u y z A → b.isRead r v y z D →
      (a.plus b).isRead (l, r) (u, v) y z E →
      asFlt ℂ (I ⊕ J) E = (asFlt ℂ I A).plus (asFlt ℂ J D) := by
  eventually M =>
  intro _ I J _ _ _ _ y z A D E ha hb he
  change _ = pairTape _ _
  rw [‡(asFlt_pairTape ℂ) I J A D]
  congr 1
  unfold isRead at ha hb he
  lin_transfer [ha, hb, he]
  intros
  rename_i ha' hb' he'
  cases ha'
  cases hb'
  exact eq_of_heq (Sigma.mk.inj he').2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
