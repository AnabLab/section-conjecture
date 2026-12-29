import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Numerators of adjoint differentials vanishing at the affine nodes
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial

/-- First-order Taylor expansion of a polynomial in two variables at a point. -/
private lemma exists_taylor {K : Type} [Field K] (p : Fin 2 → K) (q : MvPolynomial (Fin 2) K) :
    ∃ u v : MvPolynomial (Fin 2) K,
      q = C (eval p q) + u * (X 0 - C (p 0)) + v * (X 1 - C (p 1)) := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨u₁, v₁, h₁⟩ := h₁
    obtain ⟨u₂, v₂, h₂⟩ := h₂
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    simp only [map_add]
    linear_combination h₁ + h₂
  | mul_X q i hq =>
    obtain ⟨u, v, hq⟩ := hq
    fin_cases i
    · refine ⟨u * X 0 + C (eval p q), v * X 0, ?_⟩
      simp only [Fin.zero_eta, eval_X, map_mul]
      linear_combination X 0 * hq
    · refine ⟨u * X 1, v * X 1 + C (eval p q), ?_⟩
      simp only [Fin.mk_one, eval_X, map_mul]
      linear_combination X 1 * hq

/-- The coefficients of the Taylor expansion evaluate to the partial derivatives. -/
private lemma eval_pderiv_of_taylor {K : Type} [Field K] (p : Fin 2 → K)
    {q u v : MvPolynomial (Fin 2) K} {c : K}
    (hq : q = C c + u * (X 0 - C (p 0)) + v * (X 1 - C (p 1))) :
    eval p (pderiv 0 q) = eval p u ∧ eval p (pderiv 1 q) = eval p v := by
  subst hq
  constructor <;> simp [pderiv_X]

/-- Write the zero-residue adjoint as a polynomial differential over the field
of the labelled nodes. The affine equation is f and the two partials are g, h.
At each common zero the partials already cut out the reduced point. -/
theorem nodal_numerator {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (f g h P : MvPolynomial (Fin 2) K)
    (nodes : ∀ z : Fin 2 → L, aeval z f = 0 → aeval z g = 0 → aeval z h = 0 →
      ∃ p : Fin 2 → K, z = algebraMap K L ∘ p ∧ eval p P = 0 ∧
        eval p (pderiv 0 g) * eval p (pderiv 1 h) -
          eval p (pderiv 1 g) * eval p (pderiv 0 h) ≠ 0) :
    ∃ A B C : MvPolynomial (Fin 2) K, P = A * h - B * g + C * f := by
  classical
  -- The ideal of multipliers `D` with `D * P` in the ideal spanned by `f, g, h`.
  let J : Ideal (MvPolynomial (Fin 2) K) :=
    { carrier := {D | ∃ A B C : MvPolynomial (Fin 2) K, D * P = A * h - B * g + C * f}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      add_mem' := by
        rintro D₁ D₂ ⟨A₁, B₁, C₁, h₁⟩ ⟨A₂, B₂, C₂, h₂⟩
        exact ⟨A₁ + A₂, B₁ + B₂, C₁ + C₂, by linear_combination h₁ + h₂⟩
      smul_mem' := by
        rintro c D ⟨A, B, C, hD⟩
        exact ⟨c * A, c * B, c * C, by simp only [smul_eq_mul]; linear_combination c * hD⟩ }
  have mem_J {D : MvPolynomial (Fin 2) K} :
      D ∈ J ↔ ∃ A B C : MvPolynomial (Fin 2) K, D * P = A * h - B * g + C * f := Iff.rfl
  have aeval_comp (p : Fin 2 → K) (q : MvPolynomial (Fin 2) K) :
      aeval (algebraMap K L ∘ p) q = algebraMap K L (eval p q) := by
    induction q using MvPolynomial.induction_on <;> simp_all
  have hempty : zeroLocus L J = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
    rw [mem_zeroLocus_iff] at hz
    have hf := hz f ⟨0, 0, P, by ring⟩
    have hg := hz g ⟨0, -P, 0, by ring⟩
    have hh := hz h ⟨P, 0, 0, by ring⟩
    obtain ⟨p, rfl, hP, hdet⟩ := nodes z hf hg hh
    rw [aeval_comp, map_eq_zero] at hg hh
    obtain ⟨ug, vg, hg'⟩ := exists_taylor p g
    obtain ⟨uh, vh, hh'⟩ := exists_taylor p h
    obtain ⟨uP, vP, hP'⟩ := exists_taylor p P
    obtain ⟨hgx, hgy⟩ := eval_pderiv_of_taylor p hg'
    obtain ⟨hhx, hhy⟩ := eval_pderiv_of_taylor p hh'
    rw [hg, map_zero, zero_add] at hg'
    rw [hh, map_zero, zero_add] at hh'
    rw [hP, map_zero, zero_add] at hP'
    set D := ug * vh - vg * uh
    have hD : D ∈ J := by
      refine ⟨vP * ug - uP * vg, vP * uh - uP * vh, 0, ?_⟩
      linear_combination D * hP' - (vP * ug - uP * vg) * hh' + (vP * uh - uP * vh) * hg'
    have h0 := hz D hD
    rw [aeval_comp, map_eq_zero] at h0
    apply hdet
    rw [hgx, hgy, hhx, hhy, ← h0]
    simp [D]
  have htop : J = ⊤ := by
    rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := L), hempty,
      vanishingIdeal_empty]
  obtain ⟨A, B, C, hABC⟩ := mem_J.1 (htop ▸ Submodule.mem_top : (1 : MvPolynomial (Fin 2) K) ∈ J)
  exact ⟨A, B, C, by simpa using hABC⟩

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
