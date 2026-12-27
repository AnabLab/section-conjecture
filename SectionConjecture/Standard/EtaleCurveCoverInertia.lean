import SectionConjecture.Standard.EtaleCurveCover
import OAI.Algebra.LocalRing.HenselianLifting
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Localization.Integral

/-!
# Decomposition groups act trivially on étale covers

Let `N / D` be a finite étale cover of a curve over an algebraically closed field. An automorphism
over `D` that preserves a valuation ring at a point above fixes the residue field of that point. As
the cover is unramified, it fixes the image of `N`. This is the condition at horizontal valuations
in the patching of §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026), and
it makes the Galois group of an étale cover act freely on the places, for the descent of covers to
smaller constants (`Standard/EtaleCurveCoverFree.lean`).
-/

namespace SectionConjecture.Standard

open scoped TensorProduct

/-- An automorphism preserving a valuation ring with constant residue field fixes the image of a
finite étale cover of the curve (see *The p-adic section conjecture*, 6 October 2026, §3,
`prop:patching`). -/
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
    apply OAI.Algebra.LocalRing.HenselianLifting.Construction.unramified_hom_ext_of_quotient
      O (integralClosure O N) (IsLocalRing.maximalIdeal V)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) (f j) (f (σ.toAlgHom.comp j))
    ext b
    apply Ideal.Quotient.eq.mpr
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

end SectionConjecture.Standard
