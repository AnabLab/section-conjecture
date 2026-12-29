import SectionConjecture.LogBound.PlaneAnchor.MinorJacobian
import SectionConjecture.LogBound.PlaneAnchor.MinorEvaluation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- On the smooth minor open the two free partials generate the unit ideal
on any standard affine chart, over an arbitrary ring of sections. -/
theorem adjoint_gradient {A R : Type} [CommRing A] [CommRing R] {d : ℕ}
    (hd : 3 ≤ d) (c : Terms d → A) (h : IsUnit (matrix d (form c)).det)
    (φ : A →+* R) (v : Fin 3 → R) (eq : eval₂Hom φ v (form c) = 0)
    (i j k : Fin 3) (norm : v i = 1) (all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k) :
    IsCoprime (eval₂Hom φ v (pderiv j (form c))) (eval₂Hom φ v (pderiv k (form c))) := by
  rw [← Ideal.sup_eq_top_iff_isCoprime]
  by_contra hproper
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hproper
  let := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  let ψ := π.comp φ
  let E := π.comp (eval₂Hom φ v)
  have he (l : Fin 3) : E (X l) = π (v l) := by
    rw [show E = π.comp (eval₂Hom φ v) from rfl, RingHom.comp_apply, eval₂Hom_X']
  have zero (l : Fin 3) (hl : l ≠ i) : E (pderiv l (form c)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hle
    rcases all l with hli | rfl | rfl
    · contradiction
    · exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have euler := congrArg E (homogeneous c).sum_X_mul_pderiv
  rw [map_sum, Finset.sum_eq_single i, map_mul, he, norm, map_one, one_mul, map_nsmul,
    show E (form c) = 0 from (congrArg π eq).trans (map_zero π), smul_zero] at euler
  · have det : (matrix d (form (ψ ∘ c))).det ≠ 0 := by
      have u := h.map ψ
      rw [← eval₂_test d (RingHom.id A) c, eval₂_comp_left, RingHom.comp_id, eval₂_test] at u
      exact u.ne_zero
    have nonzero : π ∘ v ≠ 0 := by
      intro hz
      have hi := congrFun hz i
      simp [norm] at hi
    obtain ⟨l, hl⟩ :=
      minor_nonsingular hd (form (ψ ∘ c)) (homogeneous (ψ ∘ c)) det (π ∘ v) nonzero
    apply hl
    rw [← map_form, pderiv_map, eval_map]
    change eval₂ (π.comp φ) (π ∘ v) _ = _
    rw [← eval₂_comp_left]
    by_cases hli : l = i
    · subst l
      exact euler
    · exact zero l hli
  · intro l _ hl
    rw [map_mul, zero l hl, mul_zero]
  · simp

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
