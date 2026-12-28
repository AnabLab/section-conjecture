import SectionConjecture.LogBound.PlaneAnchor.PlaneRatioCharts
import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential
import SectionConjecture.LogBound.PlaneAnchor.AdjointAffine
import SectionConjecture.LogBound.PlaneAnchor.AdjointGradient

/-!
# Regular generators on the two plane charts

The two partials are evaluated in the order Y,Z,X of the homogeneous
coordinates. Both generators are defined on whole charts using the
unit ideal property, even where one of the partials vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial PlaneTest Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

variable {R : Type} [CommRing R] [IsNoetherianRing R] {d : ℕ} (c : Terms d → R)

/-- Evaluation on the standard projective chart. -/
def patchEval (i : Fin 3) : MvPolynomial (Fin 3) R →+* Γ((patch c i).X, ⊤) :=
  eval₂Hom (Sp.adj (patch c i).π) (ratio c i)

/-- Normalized form on the patch i. Its free coordinates are j and 0,
in that order. -/
structure Generator (i j : Fin 3) where
  w : (rd (Sp.adj (patch c i).π)).cdga.Piece 1
  cop : IsCoprime (patchEval c i (pderiv 0 (form c))) (-patchEval c i (pderiv j (form c)))
  first : (rd (Sp.adj (patch c i).π)).dx₁ (ratio c i j) =
    patchEval c i (pderiv 0 (form c)) • w
  second : (rd (Sp.adj (patch c i).π)).dx₁ (ratio c i 0) =
    (-patchEval c i (pderiv j (form c))) • w

variable (hd : 3 ≤ d) (unit : IsUnit (matrix d (form c)).det)

private theorem free_partials (i j : Fin 3) (v : Fin 3 → MvPolynomial (Fin 2) R)
    (coord : ∀ k, planeEval (patch c i) (ratio c i j) (ratio c i 0) (v k) = ratio c i k) :
    (planeEval (patch c i) (ratio c i j) (ratio c i 0)).comp (eval₂Hom C v) = patchEval c i := by
  ext k
  · simp [planeEval, patchEval, RingHom.comp_apply]
  · rw [RingHom.comp_apply, eval₂Hom_X', coord]
    exact (eval₂Hom_X' _ _ _).symm

include hd unit in
private theorem exists_generator (i j : Fin 3)
    (all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = 0)
    (v : Fin 3 → MvPolynomial (Fin 2) R)
    (coord : ∀ k, planeEval (patch c i) (ratio c i j) (ratio c i 0) (v k) = ratio c i k)
    (h₀ : ∀ k, pderiv 0 (v k) = if k = j then 1 else 0)
    (h₁ : ∀ k, pderiv 1 (v k) = if k = 0 then 1 else 0) :
    Nonempty (Generator c i j) := by
  let E := planeEval (patch c i) (ratio c i j) (ratio c i 0)
  let f := eval₂Hom C v (form c)
  have e (G : MvPolynomial (Fin 3) R) : E (eval₂Hom C v G) = patchEval c i G :=
    DFunLike.congr_fun (free_partials c i j v coord) G
  have a : E f = 0 := (e _).trans (patch_equation c i)
  have b : E (pderiv 0 f) = patchEval c i (pderiv j (form c)) := by
    unfold f
    rw [affine_partial (form c) v j 0 h₀, e]
  have h : E (pderiv 1 f) = patchEval c i (pderiv 0 (form c)) := by
    unfold f
    rw [affine_partial (form c) v 0 1 h₁, e]
  have cop : IsCoprime (E (pderiv 0 f)) (E (pderiv 1 f)) := by
    rw [b, h]
    exact adjoint_gradient hd c unit (Sp.adj (patch c i).π) (ratio c i)
      (patch_equation c i) i j 0 (ratio_self c i) all
  obtain ⟨w, ⟨hx, hy⟩, -⟩ := plane_generator_of_equation (patch c i)
    (ratio c i j) (ratio c i 0) f a cop
  rw [b, h] at cop
  refine ⟨w, cop.symm.neg_right, ?_, ?_⟩
  · rw [← h]
    exact hx
  · rw [← b]
    exact hy

include hd unit in
/-- The generator dx / F_y on Z = 1. -/
theorem z_generator : Nonempty (Generator c 1 2) := by
  apply exists_generator c hd unit 1 2 (by intro i; fin_cases i <;> decide) ![X 1, 1, X 0]
  · intro i
    fin_cases i <;> simp [planeEval, ratio_self]
  · intro i
    fin_cases i <;> simp [pderiv_X]
  · intro i
    fin_cases i <;> simp [pderiv_X]

include hd unit in
/-- The generator dt / G_r on X = 1. -/
theorem x_generator : Nonempty (Generator c 2 1) := by
  apply exists_generator c hd unit 2 1 (by intro i; fin_cases i <;> decide) ![X 1, X 0, 1]
  · intro i
    fin_cases i <;> simp [planeEval, ratio_self]
  · intro i
    fin_cases i <;> simp [pderiv_X]
  · intro i
    fin_cases i <;> simp [pderiv_X]

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
