import SectionConjecture.LogBound.SeedEstimates.FramePlacement
import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf

/-! # Restoring a numbered family to the original column coordinates -/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push push_mul std)
open Availability Nonstandard Grid PadCalculus Transport
open ScalarCopy.Labels (columns)

/-- The change of basis in `AnalyticFrame.of_columns` cancels the numbering
of both the frame and the degrees in `legFrame_family_bounds`. -/
theorem AnalyticFrame.restore_numbering {I : Type} [Fintype I] [DecidableEq I]
    {m : ℕ} (e : I ≃ Fin m) (A : Matrix I I ℂ) (d : I → ℤ) :
    push (basisMap ℂ e.symm) (push (A.submatrix e.symm e.symm) (std (d ∘ e.symm))) =
      push A (std d) := by
  have hA : A * basisMap ℂ e.symm = basisMap ℂ e.symm * A.submatrix e.symm e.symm := by
    rw [mul_basisMap, basisMap_mul]
    ext i j
    simp
  have hd : push (basisMap ℂ e.symm) (std (d ∘ e.symm)) = std d := by
    have h : push (basisMap ℂ e.symm) (std (d ∘ e.symm)) =
        std ((d ∘ e.symm) ∘ e.symm.symm) :=
      FlagGeneration.FilteredComparison.std_reindex (d ∘ e.symm) e.symm
    simpa [Function.comp_def] using h
  rw [← push_mul, ← hA, push_mul, hd]


/-- Read the true walking flag on the original index, including the centre. -/
theorem AnalyticFrame.walk_window [Tangent.Current] {n : FI}
    {X : HodgeEstimate n} {d : ℕ} (h : X.Good d) {α : Type} {W : Set α} {u : ℝ}
    (centre : α → X.B.D.Mark) (dir : α → X.ι → ℂ)
    (hr : ∀ x ∈ W, X.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u) :
    ∀ᵂ M, ∀ [IndexWorld M] [Finite (columns n).E] {p : ★ℝ → Prop} [Alcove p],
      BoundLE Limited p → ∀ y : ★α, ☆(y ∈ W) →
        ∃ A : AnalyticFrame p (columns n).E, ∀ z, InSmallDisc p z →
          A.F z = asFlt ℂ (columns n).E ✧(X.hodge (X.walk (centre y) (dir y) z)) := by
  let e := Fintype.equivFin n.α
  obtain ⟨r, C, pos, cost, bounds⟩ := legFrame_family_bounds h centre dir hr ha e
  let δ := Real.exp (-(X.K * u))
  have hd : 0 < δ := Real.exp_pos _
  eventually M =>
  intro _ _ p _ low y hy
  obtain ⟨A, _, eq⟩ := ‡(AnalyticFrame.of_columns (Z := n) e.symm pos cost bounds) low y hy
  refine ⟨A, fun z wet => ?_⟩
  have inv : 0 ≤ ☆(δ⁻¹) := by lin_transfer; exact (inv_pos.mpr hd).le
  have hl := wet inv (low inv (‡(limited_fixed δ⁻¹)))
  rw [abv_cnorm] at hl
  unfold cnorm at hl
  rw [eq z wet]
  congr 1
  lin_transfer [hy, hl]
  intros
  rename_i hy' hl'
  rw [mul_inv_lt_iff₀ hd, one_mul] at hl'
  rw [AnalyticFrame.restore_numbering, ← Displaced.hodge_legFrame h (hr _ hy') (ha _ hy') hl']

end SectionConjecture.LogBound.SeedEstimates
