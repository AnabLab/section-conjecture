import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Free coefficients and a homogeneous smoothing direction

This file proves the coefficient change of coordinates and the existence of a homogeneous
smoothing term avoiding finitely many projective points, as in C2 step 1 of the plan on
issue #2721 and issue #3028.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor
open MvPolynomial

variable {A I : Type} [CommRing A]

/-- Over any algebra on which time is a unit, replacing the free coefficients
by the actual coefficients is a polynomial change of coordinates. -/
theorem free_coefficients (f b : I → A) (w : Aˣ) :
    ∃ e : MvPolynomial I A ≃ₐ[A] MvPolynomial I A,
      (∀ i, e (X i) = C (f i) + C (w : A) * C (b i) +
        C ((w : A) ^ 2) * X i) ∧
      (∀ i, e.symm (X i) = C (((w⁻¹ : Aˣ) : A) ^ 2) *
        (X i - C (f i) - C (w : A) * C (b i))) := by
  let F : MvPolynomial I A →ₐ[A] MvPolynomial I A :=
    aeval fun i ↦ C (f i) + C (w : A) * C (b i) + C ((w : A) ^ 2) * X i
  let G : MvPolynomial I A →ₐ[A] MvPolynomial I A :=
    aeval fun i ↦ C (((w⁻¹ : Aˣ) : A) ^ 2) * (X i - C (f i) - C (w : A) * C (b i))
  have hmul : C ((w : A) ^ 2) * C (((w⁻¹ : Aˣ) : A) ^ 2) =
      (1 : MvPolynomial I A) := by
    rw [← C_mul, ← mul_pow]
    simp
  have hmul' : C (((w⁻¹ : Aˣ) : A) ^ 2) * C ((w : A) ^ 2) =
      (1 : MvPolynomial I A) := by
    rw [mul_comm]
    exact hmul
  have hFG : F.comp G = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [F, G, AlgHom.comp_apply, aeval_X, map_mul, map_sub, aeval_C,
      algebraMap_eq, AlgHom.id_apply]
    simp only [add_assoc, add_sub_cancel_left, ← mul_assoc, hmul', one_mul]
  have hGF : G.comp F = AlgHom.id A _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [F, G, AlgHom.comp_apply, aeval_X, map_add, map_mul, aeval_C,
      algebraMap_eq, AlgHom.id_apply]
    simp only [← mul_assoc, hmul, one_mul]
    ring
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF, ?_, ?_⟩
  · intro i
    exact aeval_X _ _
  · intro i
    exact aeval_X _ _

/-- Choose a homogeneous smoothing term of prescribed degree that avoids
all labelled projective points. Nonzero representatives are enough. -/
theorem smooth_direction {K V : Type} [Field K] [Infinite K] [Finite V]
    (p : V → Fin 3 → K) (hp : ∀ v, p v ≠ 0) (d : ℕ) :
    ∃ F : MvPolynomial (Fin 3) K, F.IsHomogeneous d ∧
      ∀ v, eval (p v) F ≠ 0 := by
  classical
  let _ := Fintype.ofFinite V
  let L : (Fin 3 → K) → MvPolynomial (Fin 3) K :=
    fun a ↦ ∑ i, C (a i) * X i
  have hL : ∀ v, L (p v) ≠ 0 := by
    intro v h
    apply hp v
    funext i
    have hi := congrArg (eval (Pi.single i 1)) h
    simpa [L, eval_sum, Pi.single_apply] using hi
  have hprod : (∏ v, L (p v)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hL v
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → K, eval a (∏ v, L (p v)) ≠ 0 := by
    by_contra! h
    apply hprod
    apply MvPolynomial.funext
    intro a
    simpa using h a
  have havoid : ∀ v, eval (p v) (L a) ≠ 0 := by
    intro v
    have hv : eval a (L (p v)) ≠ 0 := by
      have h := Finset.prod_ne_zero_iff.mp (show (∏ v, eval a (L (p v))) ≠ 0 by
        simpa [map_prod] using ha)
      exact h v (Finset.mem_univ v)
    simpa [L, eval_sum, mul_comm] using hv
  refine ⟨L a ^ d, ?_, ?_⟩
  · have hhom : (L a).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X (a i) i
    simpa using hhom.pow d
  · intro v
    simpa only [map_pow] using pow_ne_zero d (havoid v)

end SectionConjecture.LogBound.PlaneAnchor
