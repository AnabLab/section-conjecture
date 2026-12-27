import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Counting evaluations in the fibre over a complex abscissa

This proves C2.2 of the plan on issue #2721, in the form stated in issue #3658.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Polynomial CategoryTheory Limits

/-- A basis coordinate evaluated at `r` extends and kills multiples of `X - r`. -/
private theorem value_functional {K A B : Type} [Field K] [CommRing A] [CommRing B]
    [Algebra K[X] A] (σ : K →+* ℂ) (β : ℂ →+* B) (τ : A →+* B)
    (po : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom ((algebraMap K[X] A).comp C))
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ)) (r : ℂ) (ρ : A →ₗ[K[X]] K[X]) :
    letI := Module.compHom B β
    ∃ L : B →ₗ[ℂ] ℂ, (∀ a, L (τ a) = eval₂ σ r (ρ a)) ∧
      ∀ b, L ((τ (algebraMap K[X] A X) - β r) * b) = 0 := by
  let := Module.compHom A ((algebraMap K[X] A).comp C)
  let := Module.compHom B β
  have bc : OAI.NumberTheory.Transcendence.IsBC σ τ :=
    (OAI.NumberTheory.Transcendence.IsBC.ringHom τ).restrict_pushout po
  let f : A →ₛₗ[σ] ℂ :=
    { toFun := fun a ↦ eval₂ σ r (ρ a)
      map_add' := fun x y ↦ by rw [map_add, eval₂_add]
      map_smul' := fun s a ↦ by
        change eval₂ σ r (ρ (algebraMap K[X] A (C s) * a)) = σ s * eval₂ σ r (ρ a)
        rw [← Algebra.smul_def, map_smul, smul_eq_mul, eval₂_mul, eval₂_C] }
  obtain ⟨L, hl⟩ := bc.exists_lift f
  refine ⟨L, hl, ?_⟩
  have hmul (b : B) : L (τ (algebraMap K[X] A X) * b) = r * L b := by
    induction b using bc.induction with
    | smul s a =>
      have he : τ (algebraMap K[X] A X) * (s • τ a) = s • τ ((X : K[X]) • a) := by
        change _ * (β s * τ a) = β s * τ ((X : K[X]) • a)
        rw [Algebra.smul_def, map_mul, mul_left_comm]
      simp only [he, map_smul, hl]
      change s * eval₂ σ r (ρ ((X : K[X]) • a)) = r * (s * eval₂ σ r (ρ a))
      rw [map_smul, smul_eq_mul (X : K[X]), eval₂_mul, eval₂_X]
      exact mul_left_comm s r _
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  intro b
  rw [sub_mul, map_sub, hmul]
  change r * L b - L (r • b) = 0
  rw [map_smul, smul_eq_mul, sub_self]

/-- The value r can lie outside the image of the ground field. -/
theorem rank_at_value {K A B I : Type} [Field K] [CommRing A] [CommRing B] [Fintype I]
    [Algebra K[X] A] [Module.Finite K[X] A] [Module.Free K[X] A]
    (σ : K →+* ℂ) (β : ℂ →+* B) (τ : A →+* B)
    (po : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom ((algebraMap K[X] A).comp C))
      (CommRingCat.ofHom β) (CommRingCat.ofHom τ))
    (r : ℂ) (v : I → B →+* ℂ) (hv : ∀ i t, v i (β t) = t)
    (van : ∀ b, (∀ i, v i b = 0) → (τ (algebraMap K[X] A X) - β r) ∣ b) :
    Module.finrank K[X] A ≤ Fintype.card I := by
  let := Module.compHom B β
  let e := Module.finBasis K[X] A
  have hi : LinearIndependent ℂ (fun j i ↦ v i (τ (e j))) := by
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
    obtain ⟨L, hl, hz⟩ := value_functional σ β τ po r (e.coord j)
    have hzero := (congrArg L hb).trans (hz b)
    rw [map_sum, Finset.sum_eq_single j] at hzero
    · simpa [map_smul, hl, Module.Basis.coord_apply] using hzero
    · intro k _ hkj
      simp [map_smul, hl, Module.Basis.coord_apply, Finsupp.single_eq_of_ne hkj.symm]
    · simp
  simpa only [Fintype.card_fin, Module.finrank_pi] using hi.fintype_card_le_finrank

end SectionConjecture.LogBound.PlaneAnchor
