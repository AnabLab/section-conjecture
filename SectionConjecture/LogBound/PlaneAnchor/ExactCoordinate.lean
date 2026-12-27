/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential

/-! # Recovering the numerator of an exact plane differential

The vector field `F_y ∂_x - F_x ∂_y` descends to the coordinate ring of
the plane curve. Pairing with this field recovers the coefficient of the
normalized form, including at ramification points of either projection.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence Geo LogFam

variable {R B : Type} [CommRing R] [CommRing B]

/-- The tangent derivation on the polynomial ring preserves the ideal of the curve. -/
private theorem plane_derivation [Algebra R B]
    (e : MvPolynomial (Fin 2) R →ₐ[R] B) (F : MvPolynomial (Fin 2) R)
    (gen : Function.Surjective e) (rel : RingHom.ker e = Ideal.span {F}) :
    ∃ δ : Derivation R B B,
      δ (e (X 0)) = e (pderiv 1 F) ∧ δ (e (X 1)) = -e (pderiv 0 F) := by
  let d : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
    pderiv 1 F • pderiv 0 - pderiv 0 F • pderiv 1
  have hF : e F = 0 := by
    rw [← RingHom.mem_ker, rel]
    exact Ideal.mem_span_singleton_self _
  have hdF : d F = 0 := by
    simp only [d, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
      mul_comm (pderiv 1 F), sub_self]
  have hd (G) (hG : e G = 0) : e (d G) = 0 := by
    rw [← RingHom.mem_ker, rel, Ideal.mem_span_singleton] at hG
    obtain ⟨H, rfl⟩ := hG
    rw [Derivation.leibniz, hdF, smul_zero, add_zero, smul_eq_mul, map_mul, hF, zero_mul]
  refine ⟨Derivation.liftOfSurjective gen hd, ?_, ?_⟩
  · rw [Derivation.liftOfSurjective_apply]
    simp [d, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  · rw [Derivation.liftOfSurjective_apply]
    simp [d, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]

/-- Evaluation on the tangent derivation splits the map sending a numerator
to its multiple of the normalized one-form. -/
theorem plane_generator_split (f : R →+* B) (x y : B) (F : MvPolynomial (Fin 2) R)
    (gen : Function.Surjective (eval₂Hom f ![x, y]))
    (rel : RingHom.ker (eval₂Hom f ![x, y]) = Ideal.span {F})
    (cop : IsCoprime (eval₂Hom f ![x, y] (pderiv 1 F)) (-eval₂Hom f ![x, y] (pderiv 0 F)))
    (w : (rd f).cdga.Piece 1)
    (hx : (rd f).dx₁ x = eval₂Hom f ![x, y] (pderiv 1 F) • w)
    (hy : (rd f).dx₁ y = (-eval₂Hom f ![x, y] (pderiv 0 F)) • w) :
    ∃ L : (rd f).cdga.Piece 1 →ₗ[B] B, L w = 1 := by
  let := f.toAlgebra
  obtain ⟨δ, hδx, hδy⟩ := plane_derivation (aeval ![x, y]) F gen rel
  rw [aeval_X] at hδx hδy
  change δ x = eval₂Hom f ![x, y] (pderiv 1 F) at hδx
  change δ y = -eval₂Hom f ![x, y] (pderiv 0 F) at hδy
  have hδ : (rd f).IsOrd (RingHom.id B) δ := {
    add := map_add δ
    mul := δ.leibniz
    const := by rintro _ ⟨a, rfl⟩; exact δ.map_algebraMap a
    chain := False.elim }
  let L : (rd f).cdga.Piece 1 →ₗ[B] B :=
    hδ.triv.lift.comp (rd f).gen.symm.toLinearMap
  have hL (z : B) : L ((rd f).dx₁ z) = δ z := by
    unfold L
    rw [← Diff.gen_dx, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hδ.triv.lift_dx]
  refine ⟨L, ?_⟩
  obtain ⟨a, b, hab⟩ := cop
  have he : a • (rd f).dx₁ x + b • (rd f).dx₁ y = w := by
    rw [hx, hy, ← mul_smul, ← mul_smul, ← add_smul, hab, one_smul]
  rw [← he, map_add, map_smul, map_smul, hL, hL, hδx, hδy]
  exact hab

variable (V : SchFT R) (x y : Γ(V.X, ⊤)) (F : MvPolynomial (Fin 2) R)
    (gen : Function.Surjective (planeEval V x y))
    (rel : RingHom.ker (planeEval V x y) = Ideal.span {F})
    (cop : IsCoprime (planeEval V x y (pderiv 1 F)) (-planeEval V x y (pderiv 0 F)))
    (w : (rd (Sp.adj V.π)).cdga.Piece 1)
    (hx : (rd (Sp.adj V.π)).dx₁ x = planeEval V x y (pderiv 1 F) • w)
    (hy : (rd (Sp.adj V.π)).dx₁ y = (-planeEval V x y (pderiv 0 F)) • w)

include gen rel cop hx hy

/-- The numerator of the differential of a specified polynomial is uniquely
determined in the coordinate ring. -/
theorem plane_exact_iff (A : Γ(V.X, ⊤)) (H : MvPolynomial (Fin 2) R) :
    A • w = (rd (Sp.adj V.π)).dx₁ (planeEval V x y H) ↔
      A = planeEval V x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F) := by
  obtain ⟨L, hL⟩ := plane_generator_split (Sp.adj V.π) x y F gen rel cop w hx hy
  rw [plane_exact V x y F w hx hy H]
  constructor
  · intro h
    simpa only [map_smul, hL, smul_eq_mul, mul_one] using congrArg L h
  · rintro rfl
    rfl

/-- A regular primitive exists precisely when the numerator is represented
by a polynomial Jacobian modulo the equation of the curve. -/
theorem plane_primitive_iff (A : Γ(V.X, ⊤)) :
    (∃ z, A • w = (rd (Sp.adj V.π)).dx₁ z) ↔
      ∃ H : MvPolynomial (Fin 2) R,
        A = planeEval V x y (pderiv 0 H * pderiv 1 F - pderiv 1 H * pderiv 0 F) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨H, rfl⟩ := gen z
    exact ⟨H, (plane_exact_iff V x y F gen rel cop w hx hy A H).mp hz⟩
  · rintro ⟨H, hH⟩
    exact ⟨_, (plane_exact_iff V x y F gen rel cop w hx hy A H).mpr hH⟩

end SectionConjecture.LogBound.PlaneTest
