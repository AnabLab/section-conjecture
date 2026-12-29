import SectionConjecture.LogBound.PlaneAnchor.FaceLocation

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

/-- Parametrize the whole punctured vertical chart in the free coordinates.
There is no condition on the size of the auxiliary coefficient family. -/
theorem PlaneChart.lift_vertical
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F)
    (s : S.H.Pt) {T : Type} [TopologicalSpace T] (u : T → Option τ → ℂ)
    (hu : Continuous u) (hw : ∀ t, u t none ≠ 0)
    (hf : ∀ t, eval₂ s.toRingHom (u t) F ≠ 0) :
    ∃ y : T → P.star.U.H.Pt, Continuous y ∧ (∀ t, P.base.pt (y t) = s) ∧
      ∀ t i, P.coords (y t) (X i) = u t i := by
  have lift (t : T) : ∃ x, P.coords x = eval₂Hom s.toRingHom (u t) := by
    refine FaceLocation.exists_coords P (eval₂Hom s.toRingHom (u t)) (fun r => ?_) (hf t) ?_
    · exact (eval₂Hom_C _ _ _).trans (s.commutes' r)
    · exact (eval₂Hom_X' _ _ _).trans_ne (hw t)
  choose y hy using lift
  refine ⟨y, P.coords_continuous y (fun p => ?_), fun t => Sol.ext fun a => ?_, fun t i => ?_⟩
  · simp only [hy]
    exact FaceLocation.continuous_eval (S := S) (b := fun _ : T => s) (v := u)
      continuous_const (fun i => (continuous_apply i).comp hu) p
  · rw [← PlaneChart.coords_C, hy]
    exact eval₂Hom_C _ _ _
  · rw [hy, eval₂Hom_X']

end SectionConjecture.LogBound.PlaneAnchor
