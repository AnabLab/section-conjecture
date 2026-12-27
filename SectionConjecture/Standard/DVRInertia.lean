import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Smooth.Fiber
import SectionConjecture.Ported.TauCeti.RamificationInertia.Unramified

/-!
# Étaleness of the integral closure from trivial inertia

Let `R` be a Dedekind domain with fraction field `T` of characteristic zero, and `E/T` a finite
Galois extension. If every valuation of `E` over `R` has trivial inertia, then the integral
closure of `R` in `E` is étale over `R`. There is no condition on the residue fields: a maximal
prime of the integral closure with trivial inertia group is unramified, including when the
residue field extension is inseparable (`Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal`).
-/

namespace SectionConjecture.Standard

open IsDedekindDomain

/-- If every valuation above a Dedekind domain has trivial inertia, the integral closure in a
finite Galois extension of its characteristic-zero fraction field is étale. There is no
condition on the residue fields. -/
theorem etale_of_trivial_inertia (R T E : Type) [CommRing R] [IsDedekindDomain R]
    [Field T] [Field E] [CharZero T] [Algebra R T] [IsFractionRing R T] [Algebra T E]
    [Algebra R E] [IsScalarTower R T E] [FiniteDimensional T E] [IsGalois T E]
    (hfix : ∀ V : ValuationSubring E, (∀ r : R, algebraMap R E r ∈ V) → V ≠ ⊤ →
      ∀ σ : Gal(E / T), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
        (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) :
    Algebra.Etale R (integralClosure R E) := by
  classical
  let B := integralClosure R E
  let G := Gal(E / T)
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension R T E B
  have : IsDedekindDomain B := integralClosure.isDedekindDomain R T E
  have : Module.Finite R B := IsIntegralClosure.finite R T E B
  have : Algebra.FinitePresentation R B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.IsTorsionFree R E :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (by
      rw [IsScalarTower.algebraMap_eq R T E]
      exact (algebraMap T E).injective.comp (IsFractionRing.injective R T))
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R E
  let : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction R T E B
  have : IsGaloisGroup G R B := IsGaloisGroup.of_isFractionRing G R B T E
  have hsmul (g : G) (a : B) : algebraMap B E (g • a) = g (algebraMap B E a) :=
    algebraMap_galRestrict_apply R g a
  change Algebra.Etale R B
  suffices Algebra.FormallyUnramified R B from Algebra.Etale.of_formallyUnramified_of_flat
  refine Algebra.formallyUnramified_iff_forall.mpr fun ⟨Q, hQ⟩ ↦ ?_
  let : Q.IsPrime := hQ
  by_cases hn : Q = ⊥
  · subst Q
    have : IsLocalization ((⊥ : Ideal B).primeCompl) E := by
      rw [Ideal.primeCompl_bot]
      infer_instance
    let e : E ≃ₐ[B] Localization.AtPrime (⊥ : Ideal B) :=
      IsLocalization.algEquiv ((⊥ : Ideal B).primeCompl) E _
    have : Algebra.FormallyUnramified R T :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors R)
    have : Algebra.FormallyUnramified T E := Algebra.FormallyUnramified.of_isSeparable T E
    have : Algebra.FormallyUnramified R E := Algebra.FormallyUnramified.comp R T E
    exact Algebra.FormallyUnramified.of_equiv (e.restrictScalars R)
  have : Q.IsMaximal := hQ.isMaximal hn
  let v : HeightOneSpectrum B := ⟨Q, hQ, hn⟩
  let V := v.valuationSubringAtPrime E
  have hV : V = (v.valuation E).valuationSubring :=
    v.valuationSubringAtPrime_eq_valuationSubring
  have hVle (x : E) : x ∈ V ↔ v.valuation E x ≤ 1 := by
    rw [hV]
    exact (v.valuation E).mem_valuationSubring_iff x
  have hVlt (x : E) : V.valuation x < 1 ↔ v.valuation E x < 1 := by
    rw [hV]
    exact (Valuation.isEquiv_iff_val_lt_one.mp
      (v.valuation E).isEquiv_valuation_valuationSubring.symm)
  have hVne : V ≠ ⊤ := by
    intro h
    exact ((Valuation.valuationSubring_eq_top_iff (v.valuation E)).mp (hV.symm.trans h))
      inferInstance
  have hfrac (x : V) :
      ∃ (a b : B), b ∉ Q ∧ (x : E) = algebraMap B E a / algebraMap B E b := by
    have hx : (x : E) ∈ V.toSubring := x.2
    rw [show V.toSubring =
      (Localization.subalgebra.ofField E v.asIdeal.primeCompl
        v.asIdeal.primeCompl_le_nonZeroDivisors).toSubring from
      v.valuationSubringAtPrime_toSubring] at hx
    change ∃ (a b : B) (_ : b ∈ v.asIdeal.primeCompl),
      (x : E) = algebraMap B E a * (algebraMap B E b)⁻¹ at hx
    obtain ⟨a, b, hb, hab⟩ := hx
    exact ⟨a, b, hb, by simpa only [div_eq_mul_inv] using hab⟩
  have hne (b : B) (hb : b ∉ Q) : algebraMap B E b ≠ 0 := by
    intro h
    have hz : b = 0 := (IsFractionRing.injective B E) (h.trans (map_zero _).symm)
    exact hb (hz ▸ Q.zero_mem)
  have hden (σ : G) (hσ : σ ∈ Q.inertia G) {b : B} (hb : b ∉ Q) : σ • b ∉ Q := by
    intro hs
    have := Q.sub_mem hs (Ideal.mem_inertia.mp hσ b)
    exact hb (by simpa using this)
  have hpres (σ : G) (hσ : σ ∈ Q.inertia G) {x : E} (hx : x ∈ V) : σ x ∈ V := by
    obtain ⟨a, b, hb, hab⟩ := hfrac ⟨x, hx⟩
    change x = _ at hab
    rw [hVle, hab, map_div₀, ← hsmul σ a, ← hsmul σ b, map_div₀,
      v.valuation_eq_one_iff_notMem.mpr (hden σ hσ hb), div_one]
    exact v.valuation_le_one _
  have hinertia (σ : G) (hσ : σ ∈ Q.inertia G) : σ = 1 := by
    refine hfix V (fun r ↦ ?_) hVne σ (fun x ↦ ⟨fun hx ↦ ?_, hpres σ hσ⟩) (fun x ↦ ?_)
    · rw [IsScalarTower.algebraMap_apply R B E, hVle]
      exact v.valuation_le_one _
    · have h := hpres σ⁻¹ ((Q.inertia G).inv_mem hσ) hx
      change σ.symm (σ x) ∈ V at h
      rw [σ.symm_apply_apply x] at h
      exact h
    · obtain ⟨a, b, hb, hab⟩ := hfrac x
      have hb' : σ • b ∉ Q := hden σ hσ hb
      have hnum : (σ • a) * b - a * (σ • b) ∈ Q := by
        convert Q.sub_mem (Q.mul_mem_right b (Ideal.mem_inertia.mp hσ a))
          (Q.mul_mem_left a (Ideal.mem_inertia.mp hσ b)) using 1
        ring
      have hb0 := hne b hb
      have hb0' := hne (σ • b) hb'
      rw [hVlt, hab, map_div₀, ← hsmul σ a, ← hsmul σ b, div_sub_div _ _ hb0' hb0,
        ← map_mul, ← map_mul, ← map_sub, map_div₀, map_mul,
        v.valuation_eq_one_iff_notMem.mpr hb', v.valuation_eq_one_iff_notMem.mpr hb,
        mul_one, div_one]
      exact (v.valuation_lt_one_iff_mem _).mpr (by simpa only [mul_comm] using hnum)
  exact (Ideal.isUnramifiedAt_iff_inertia_eq_bot_of_isMaximal (R := R) (G := G) Q).mpr
    ((Subgroup.eq_bot_iff_forall _).mpr hinertia)

/-- Trivial inertia over a DVR implies étaleness, with no condition on its residue field. -/
theorem etale_of_trivial_inertia_dvr (R T E : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R]
    [Field T] [Field E] [CharZero T] [Algebra R T] [IsFractionRing R T] [Algebra T E]
    [Algebra R E] [IsScalarTower R T E] [FiniteDimensional T E] [IsGalois T E]
    (hfix : ∀ V : ValuationSubring E, (∀ r : R, algebraMap R E r ∈ V) → V ≠ ⊤ →
      ∀ σ : Gal(E / T), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
        (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) :
    Algebra.Etale R (integralClosure R E) :=
  etale_of_trivial_inertia R T E hfix

end SectionConjecture.Standard
