import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Simple-root closure through étale algebras

This file proves the étale step N3 in H9 of issue #2098, as specified in issue #3228.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.Analytic

namespace SeriesEtale

/-- Simple-root closure includes the inverses of units that belong to the subring. -/
private theorem inv_mem {A : Type*} [CommRing A] (C : Subring A)
    (hsimple : ∀ F : Polynomial A, (∀ k, F.coeff k ∈ C) →
      ∀ y : A, F.eval y = 0 → IsUnit (F.derivative.eval y) → y ∈ C)
    (u : Aˣ) (hu : (u : A) ∈ C) : (↑(u⁻¹) : A) ∈ C := by
  apply hsimple (Polynomial.C (u : A) * Polynomial.X - 1)
  · intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X]
    apply C.sub_mem
    · split_ifs
      · exact hu
      · exact C.zero_mem
    · by_cases hk : k = 0 <;> simp [Polynomial.coeff_one, hk]
  · simp
  · simp

/-- Evaluating a polynomial stays in a subring containing its coefficients and argument. -/
private theorem aeval_mem {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (C : Subring A) (hR : ∀ a : R, algebraMap R A a ∈ C)
    {x : A} (hx : x ∈ C) (p : Polynomial R) : Polynomial.aeval x p ∈ C := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact C.sum_mem fun i _ ↦ C.mul_mem (hR _) (C.pow_mem hx i)

end SeriesEtale

/-- A subring of a local ring that contains every root with unit derivative
of a polynomial over the subring also contains the image of an étale algebra
whenever it contains the image of the base. -/
theorem mem_of_etale {R B A : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.Etale R B] [CommRing A] [IsLocalRing A] (C : Subring A)
    (hsimple : ∀ F : Polynomial A, (∀ k, F.coeff k ∈ C) →
      ∀ y : A, F.eval y = 0 → IsUnit (F.derivative.eval y) → y ∈ C)
    (φ : B →+* A) (hR : ∀ a : R, φ (algebraMap R B a) ∈ C) (b : B) :
    φ b ∈ C := by
  let : Algebra R A := (φ.comp (algebraMap R B)).toAlgebra
  let φₐ : B →ₐ[R] A := ⟨φ, fun _ ↦ rfl⟩
  let Q : Ideal B := (IsLocalRing.maximalIdeal A).comap φ
  obtain ⟨s, hs, hEt⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hsunit : IsUnit (φₐ s) := IsLocalRing.notMem_maximalIdeal.mp hs
  let ψ : Localization.Away s →ₐ[R] A := IsLocalization.Away.liftAlgHom s (f := φₐ) hsunit
  obtain ⟨P⟩ := hEt.nonempty_standardEtalePresentation
  have hmap := P.hasMap.map ψ
  have hx : ψ P.x ∈ C := by
    apply hsimple (P.f.map (algebraMap R A))
    · intro k
      rw [Polynomial.coeff_map]
      exact hR _
    · simpa only [Polynomial.eval_map_algebraMap] using hmap.1
    · simpa only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap] using
        StandardEtalePair.HasMap.isUnit_derivative_f P.P hmap
  have heval (p : Polynomial R) : Polynomial.aeval (ψ P.x) p ∈ C :=
    SeriesEtale.aeval_mem C hR hx p
  obtain ⟨p, n, hp⟩ :=
    P.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap B (Localization.Away s) b)
  have he := congrArg ψ hp
  simp only [map_mul, map_pow, ← Polynomial.aeval_algHom_apply] at he
  obtain ⟨u, hu⟩ := hmap.2.pow n
  have humem : (u : A) ∈ C := hu ▸ C.pow_mem (heval P.g) n
  have hinv := SeriesEtale.inv_mem C hsimple u humem
  have hmul := C.mul_mem (heval p) hinv
  rw [← he, ← hu, Units.mul_inv_cancel_right] at hmul
  have hψ : ψ (algebraMap B (Localization.Away s) b) = φ b :=
    IsLocalization.Away.lift_eq s (g := φ) hsunit b
  rwa [hψ] at hmul

end SectionConjecture.LogBound.Analytic
