import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Bounding the rank of a finite free chart by evaluations at its poles -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial CategoryTheory Limits OAI.NumberTheory.Transcendence

private theorem pole_functional {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K[X] A] (σ : K →+* ℂ) (β : ℂ →+* B) (τ : A →+* B)
    (po : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom ((algebraMap K[X] A).comp C))
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ)) (ρ : A →ₗ[K[X]] K[X]) :
    letI := Module.compHom B β
    ∃ L : B →ₗ[ℂ] ℂ, (∀ a, L (τ a) = σ (eval 0 (ρ a))) ∧
      ∀ b, L (τ (algebraMap K[X] A X) * b) = 0 := by
  let := Module.compHom A ((algebraMap K[X] A).comp C)
  let := Module.compHom B β
  have bc : IsBC σ τ := (IsBC.ringHom τ).restrict_pushout po
  let f : A →ₛₗ[σ] ℂ :=
    { toFun := fun a => σ (eval 0 (ρ a))
      map_add' := fun x y => by rw [map_add, eval_add, map_add]
      map_smul' := fun r a => by
        change σ (eval 0 (ρ (algebraMap K[X] A (C r) * a))) = σ r * σ (eval 0 (ρ a))
        rw [← Algebra.smul_def, map_smul, smul_eq_mul, eval_mul, eval_C, map_mul] }
  obtain ⟨L, hl⟩ := bc.exists_lift f
  refine ⟨L, hl, ?_⟩
  intro b
  induction b using bc.induction with
  | smul s a =>
    have he : τ (algebraMap K[X] A X) * (s • τ a) = s • τ ((X : K[X]) • a) := by
      change _ * (β s * τ a) = β s * τ ((X : K[X]) • a)
      rw [Algebra.smul_def, map_mul, mul_left_comm]
    rw [he, map_smul, hl]
    change s • σ (eval 0 (ρ ((X : K[X]) • a))) = 0
    rw [map_smul, smul_eq_mul (X : K[X]), eval_mul, eval_X, zero_mul, map_zero, smul_zero]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, add_zero]

/-- If simultaneous vanishing at the poles implies divisibility by the
chart parameter, the pole evaluations separate the reduced basis vectors. -/
theorem pole_rank {K A B I : Type} [Field K] [CommRing A] [CommRing B] [Fintype I]
    [Algebra K[X] A] [Module.Finite K[X] A] [Module.Free K[X] A]
    (σ : K →+* ℂ) (β : ℂ →+* B) (τ : A →+* B)
    (po : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom ((algebraMap K[X] A).comp C))
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ))
    (v : I → B →+* ℂ) (hv : ∀ i t, v i (β t) = t)
    (van : ∀ b, (∀ i, v i b = 0) → τ (algebraMap K[X] A X) ∣ b) :
    Module.finrank K[X] A ≤ Fintype.card I := by
  let := Module.compHom B β
  let e := Module.finBasis K[X] A
  have hi : LinearIndependent ℂ (fun j i => v i (τ (e j))) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc j
    have hv' : ∀ i, v i (∑ k, c k • τ (e k)) = 0 := by
      intro i
      have hs (k) : v i (c k • τ (e k)) = c k * v i (τ (e k)) := by
        change v i (β (c k) * τ (e k)) = _
        rw [map_mul, hv]
      rw [map_sum]
      simp only [hs]
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using congrFun hc i
    obtain ⟨b, hb⟩ := van _ hv'
    obtain ⟨L, hl, hz⟩ := pole_functional σ β τ po (e.coord j)
    have hzero := (congrArg L hb).trans (hz b)
    rw [map_sum, Finset.sum_eq_single j] at hzero
    · simpa [map_smul, hl, Module.Basis.coord_apply] using hzero
    · intro k _ hkj
      simp [map_smul, hl, Module.Basis.coord_apply, Finsupp.single_eq_of_ne hkj.symm]
    · simp
  simpa only [Fintype.card_fin, Module.finrank_pi] using hi.fintype_card_le_finrank

end SectionConjecture.LogBound.PlaneAnchor
