import SectionConjecture.Standard.EtaleCurveCover
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Localization.Integral

/-!
# Decomposition groups act trivially on étale covers

Let `N / D` be a finite étale cover of a curve over an algebraically closed field. An automorphism
over `D` that preserves a valuation ring at a point above fixes the residue field of that point.
As the cover is unramified, it fixes the image of `N`. This is the condition at horizontal
valuations in the patching of §3 (`prop:patching`) of *The p-adic section conjecture*.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

/-- Two homomorphisms from an unramified algebra to a local domain that agree modulo the maximal
ideal are equal. -/
theorem algHom_eq_of_sub_mem {O B V : Type} [CommRing O] [CommRing B] [CommRing V] [IsDomain V]
    [IsLocalRing V] [Algebra O B] [Algebra O V] [Algebra.EssFiniteType O B]
    [Algebra.FormallyUnramified O B] (f g : B →ₐ[O] V)
    (h : ∀ b, f b - g b ∈ IsLocalRing.maximalIdeal V) : f = g := by
  obtain ⟨t, ht1, ht2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := O)
    (S := B)).mp inferInstance
  let F : B ⊗[O] B →ₐ[O] V := Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _
  have h1 (x : B ⊗[O] B) : F x - f (Algebra.TensorProduct.lmul' O x) ∈
      IsLocalRing.maximalIdeal V := by
    induction x with
    | add x y hx hy =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact add_mem hx hy
    | tmul x y =>
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lmul'_apply_tmul, map_mul,
        ← mul_sub, ← neg_sub, mul_neg]
      exact neg_mem (Ideal.mul_mem_left _ _ (h y))
  have h2 : F t ≠ 0 := by
    intro h3
    have h4 := h1 t
    rw [h3, ht2, map_one, zero_sub, neg_mem_iff] at h4
    exact (IsLocalRing.maximalIdeal.isMaximal V).ne_top ((Ideal.eq_top_iff_one _).mpr h4)
  ext b
  have h3 := congrArg F (ht1 b)
  rw [map_mul, map_zero, map_sub] at h3
  simp only [F, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] at h3
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h2)).symm

/-- **Trivial decomposition groups.** -/
theorem apply_eq_of_isEtaleCurveCover {K D Ω N : Type} [Field K] [Field D] [Algebra K D] [Field Ω]
    [Algebra D Ω] [CommRing N] [Algebra D N] (hN : IsEtaleCurveCover K D N) (j : N →ₐ[D] Ω)
    (V : ValuationSubring Ω) (hK : ∀ c : K, algebraMap D Ω (algebraMap K D c) ∈ V)
    (hres : ∀ x ∈ V, ∃ c : K, x - algebraMap D Ω (algebraMap K D c) ∈ V.nonunits)
    (σ : Ω ≃ₐ[D] Ω) (hσ : ∀ x, σ x ∈ V ↔ x ∈ V) (n : N) : σ (j n) = j n := by
  let O : ValuationSubring D := V.comap (algebraMap D Ω)
  have := hN.finite
  have : Algebra.Etale O (integralClosure O N) := hN.etale_integralClosure O hK
  let i : O →+* V := ((algebraMap D Ω).comp O.subtype).codRestrict V.toSubring fun x ↦ x.2
  let : Algebra O V := i.toAlgebra
  have hint (l : N →ₐ[D] Ω) (b : integralClosure O N) : l b ∈ V := by
    have h1 : IsIntegral O (b : N) := b.2
    have h2 : IsIntegral V (l b) := h1.map_of_comp_eq i l.toRingHom (RingHom.ext fun x ↦
      (l.commutes (x : D)).symm)
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
    exact hy ▸ y.2
  let f (l : N →ₐ[D] Ω) : integralClosure O N →ₐ[O] V :=
    { (l.toRingHom.comp (algebraMap (integralClosure O N) N)).codRestrict V.toSubring (hint l) with
      commutes' := fun x ↦ Subtype.ext (l.commutes (x : D)) }
  have hσn {x : Ω} (hx : x ∈ V.nonunits) : σ x ∈ V.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff_or] at hx ⊢
    refine hx.imp (fun h ↦ by rw [h, map_zero]) fun h ↦ ?_
    rwa [← map_inv₀, hσ]
  have hfg : f j = f (σ.toAlgHom.comp j) := by
    refine algHom_eq_of_sub_mem _ _ fun b ↦ ?_
    obtain ⟨c, hc⟩ := hres _ (hint j b)
    have h1 := hσn hc
    rw [map_sub, σ.commutes] at h1
    have h2 : j b - σ (j b) ∈ V.nonunits := by
      have := V.valuation.map_sub (j b - algebraMap D Ω (algebraMap K D c))
        (σ (j b) - algebraMap D Ω (algebraMap K D c))
      rw [sub_sub_sub_cancel_right] at this
      rw [ValuationSubring.mem_nonunits_iff] at hc h1 ⊢
      exact this.trans_lt (max_lt hc h1)
    obtain ⟨h3, h4⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).mp h2
    exact h4
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors O) n
    (Algebra.IsIntegral.isIntegral (R := D) n)
  have h1 : j (m • n) = σ (j (m • n)) :=
    congrArg Subtype.val (DFunLike.congr_fun hfg (⟨m • n, hm⟩ : integralClosure O N))
  have h2 : (m • n : N) = algebraMap D N (m : O) * n := by
    rw [Submonoid.smul_def, Algebra.smul_def]
    rfl
  have h3 : algebraMap D Ω (m : O) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact fun h ↦ nonZeroDivisors.ne_zero m.2 (Subtype.ext h)
  rw [h2, map_mul, j.commutes, map_mul, σ.commutes] at h1
  exact (mul_left_cancel₀ h3 h1).symm

/-- A nonzero finite étale algebra over a field has a point in an algebraically closed extension. -/
theorem exists_algHom_of_finite {D Ω N : Type} [Field D] [Field Ω] [IsAlgClosed Ω] [Algebra D Ω]
    [CommRing N] [Nontrivial N] [Algebra D N] [Module.Finite D N] : Nonempty (N →ₐ[D] Ω) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal N
  let := Ideal.Quotient.field m
  have : Module.Finite D (N ⧸ m) := Module.Finite.of_surjective (Ideal.Quotient.mkₐ D m).toLinearMap
    Ideal.Quotient.mk_surjective
  exact ⟨(IsAlgClosed.lift (R := D) (S := N ⧸ m) (M := Ω)).comp (Ideal.Quotient.mkₐ D m)⟩

end SectionConjecture.Phase2
