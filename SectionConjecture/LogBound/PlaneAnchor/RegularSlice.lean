import SectionConjecture.LogBound.PlaneAnchor.AdjointAffine
import SectionConjecture.LogBound.PlaneAnchor.AdjointGradient
import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.InfinityOpen

/-!
# Two projection tests on each marked fibre of the pencil

Use the same minor as the smooth coefficient and the same simple
intersection with infinity as the adjoint frame. The free affine
coordinates are ordered x, y on the chart with Z = 1.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open MvPolynomial PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H : Hall} {d : ℕ} (L : Polynomial H.A) (F : MvPolynomial (Fin 2) H.A)

/-- The data on a single fibre needed to project the equation. -/
structure RegularSlice (d : ℕ) (s : H.Mark) : Prop where
  equation : ∃ G : MvPolynomial (Fin 3) ℂ, G.IsHomogeneous d ∧
    MvPolynomial.eval ![1, 0, 0] G ≠ 0 ∧
    (∀ y : ℂ, MvPolynomial.eval ![y, 0, 1] G = 0 →
      MvPolynomial.eval ![y, 0, 1] (MvPolynomial.pderiv 0 G) ≠ 0) ∧
    (∀ a b : ℂ, MvPolynomial.eval ![a, b] (MvPolynomial.map (H.eval s) F) =
      MvPolynomial.eval ![b, 1, a] G) ∧
    ∀ z : ℂ, (L.map (H.eval s)).eval z = MvPolynomial.eval ![1, 0, -z] G
  smooth : ∀ v, let f := MvPolynomial.map (H.eval s) F
    MvPolynomial.eval v f = 0 → MvPolynomial.eval v (MvPolynomial.pderiv 0 f) = 0 →
      MvPolynomial.eval v (MvPolynomial.pderiv 1 f) ≠ 0

private theorem affine_read (φ : H.A →+* ℂ) (v : Fin 2 → ℂ)
    (G : MvPolynomial (Fin 3) H.A) :
    eval v (MvPolynomial.map φ (eval₂Hom C ![X 1, 1, X 0] G)) =
      eval₂Hom φ ![v 1, 1, v 0] G := by
  have e : (eval₂Hom φ v).comp (eval₂Hom C ![X 1, 1, X 0]) =
      eval₂Hom φ ![v 1, 1, v 0] := by
    ext j
    · simp
    · fin_cases j <;> simp
  rw [← eval₂_eq_eval_map]
  exact DFunLike.congr_fun e G

/-- The leading coefficient in the sheared ordinate at slope s. -/
def leadingTest (a : Terms d → H.A) : Polynomial H.A :=
  eval₂ Polynomial.C ![1, 0, -Polynomial.X] (form a)

private theorem leading_read (a : Terms d → H.A) (φ : H.A →+* ℂ) (z : ℂ) :
    ((leadingTest a).map φ).eval z = eval ![1, 0, -z] (form (φ ∘ a)) := by
  let f := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom φ)
  change f (eval₂ Polynomial.C _ (form a)) = _
  rw [eval₂_comp_left, ← map_form, ← eval₂_eq_eval_map]
  congr 1
  · ext r
    simp [f]
  · funext i
    fin_cases i <;> simp [f]

/-- The projection argument applies at every mark of this open. -/
theorem regular_slice (hd : 3 ≤ d) (a : Terms d → H.A)
    (minor : IsUnit (matrix d (form a)).det) (inf : IsUnit (infinityTest a))
    (s : H.Mark) :
    RegularSlice (leadingTest a) (eval₂Hom C ![X 1, 1, X 0] (form a)) d s := by
  let φ := H.eval s
  have live := (inf.map φ).ne_zero
  rw [map_infinityTest] at live
  have hom := homogeneous (φ ∘ a)
  obtain ⟨lead, simple⟩ := (infinity_cut hd _ hom).mp live
  constructor
  · refine ⟨_, hom, lead, simple, ?_, leading_read a φ⟩
    intro x y
    rw [affine_read, ← map_form, ← eval₂_eq_eval_map]
    rfl
  intro v f h hx
  dsimp only [f] at h hx ⊢
  rw [affine_read] at h
  have cop := adjoint_gradient hd a minor φ ![v 1, 1, v 0] h 1 2 0 rfl (by decide)
  rw [pderiv_map, Adjoint.affine_partial _ _ 2 0
    (by intro i; fin_cases i <;> simp [pderiv_X]), affine_read] at hx
  rw [pderiv_map, Adjoint.affine_partial _ _ 0 1
    (by intro i; fin_cases i <;> simp [pderiv_X]), affine_read]
  exact cop.ne_zero_or_ne_zero.resolve_left (not_not.mpr hx)

end SectionConjecture.LogBound.PlaneAnchor.Comb
