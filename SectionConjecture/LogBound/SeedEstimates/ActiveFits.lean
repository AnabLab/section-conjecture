import SectionConjecture.LogBound.SeedEstimates.ReadStage
import SectionConjecture.LogBound.SeedEstimates.VertexMinor
import SectionConjecture.LogBound.SeedEstimates.SampledBounds

/-!
# A fixed filtration range at a moving vertex

The grading fixes the range before choosing a compact window, the horizontal
curves or a sampling circle. Reading the same active flag in any matching
stage frame preserves that range.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Fits InScale inScale_some)
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves} {g : Grading m} {W : Set P}

/-- The ordinary degree bound is independent of the analytic data. -/
def Grading.activeBound (g : Grading m) : ℕ := (inScale_some g.d).choose

/-- All punctured readings at this vertex fit the fixed range, without a
uniform estimate on the period matrix. -/
theorem Plan.atVertex.fits (h : d.atVertex l g u W) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      Fits g.activeBound (d.read l u p z) := by
  obtain ⟨r, C, Φ, hr, -, hf, hs⟩ := h
  have hd : InScale g.activeBound g.d := (inScale_some g.d).choose_spec
  refine ⟨r, hr, ?_⟩
  intro p hp z hz hzr
  rw [d.read_eq, (hs p hp).1 z hz hzr]
  exact ((hd.fits.push (hf p hp z hzr).2.1).image (mbij_basisMap g.i).surjective).push
    (B p).P.isUnit

/-- The stage reading at every sample fits the very same ordinary bound. -/
theorem Plan.atVertex.sample_fits (h : d.atVertex l g u W) :
    ∀ᵂ M, ∀ [IndexWorld M] {I : Type} [FrameIx I] [Finite I]
      (y : ★P) {S : ★ℝ} (z : ★ℂ) (A : iFlt ℂ I),
      ☆(y ∈ W) → Huge S → cnorm z = sExp (-S) →
      d.isRead l u y z A →
      Fits g.activeBound (asFlt ℂ I A) := by
  obtain ⟨r, hr, hf⟩ := h.fits
  eventually M =>
  intro _ I _ _ y S z A hy hS hz ha
  have hn := (sampled_bounds hS hz).1
  have hr' := ‡(SafeBill.fixed r hr.le)
  have hsmall : Tiny (cnorm z) := by
    rw [hz, RealAPI.exp_neg]
    exact hS.exp.inv
  have lt := hsmall.lt_of_not_tiny (hr'.not_tiny (by transfer; exact hr.ne')) hr'.nonneg
  have hs : ☆(‖z‖ < r) := by
    unfold cnorm at lt
    transfer +merge [lt]
    exact lt
  unfold Plan.isRead at ha
  have hb := ‡(natCast_star g.activeBound)
  refine ((‡(asFlt_fits ℂ) I A g.activeBound).mpr ?_).1
  transfer +merge [hy, hn, hs, ha, hb]
  cases ha
  rw [hb]
  exact hf _ hy _ hn hs

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
