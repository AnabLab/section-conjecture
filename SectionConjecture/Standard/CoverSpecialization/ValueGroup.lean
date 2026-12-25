import SectionConjecture.Standard.CoverSpecialization.DiscreteDomination
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.IsTensorProduct

/-!
# Functions at the generic points of the special fibre

Let `A` be a smooth algebra over a valuation ring `W` which is a union of discrete valuation rings,
and `ξ` a minimal prime over the maximal ideal of `W`. Every element of `A_ξ` is an element of `W`
times a unit.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open TensorProduct

/-- The case of a discrete valuation ring. -/
theorem exists_mul_eq_of_smooth_of_isDiscreteValuationRing {R A : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A] (q : Ideal A)
    (hq : q ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A)).minimalPrimes) (c : A) :
    (∃ s ∉ q, s * c = 0) ∨ ∃ s ∉ q, ∃ t ∉ q, ∃ w : R, s * c = t * algebraMap R A w := by
  have hqp : q.IsPrime := hq.1.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let I := (IsLocalRing.maximalIdeal R).map (algebraMap R A)
  have hI : I = Ideal.span {algebraMap R A π} := by
    rw [← Set.image_singleton, ← Ideal.map_span, ← hπ.maximalIdeal_eq]
  have hIrad : I.IsRadical := by
    rw [Ideal.isRadical_iff_quotient_reduced]
    let κ := R ⧸ IsLocalRing.maximalIdeal R
    let _ : Field κ := Ideal.Quotient.field _
    have : IsReduced (κ ⊗[R] A) := TauCeti.isReduced_of_smooth κ _
    exact isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A
      (IsLocalRing.maximalIdeal R)).injective
  let S := Localization.AtPrime q
  have hmax : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap A S (algebraMap R A π)} := by
    refine le_antisymm ?_ ?_
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      obtain ⟨s, hs, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hq hx
      have hsx : s * x ∈ I := hIrad ⟨n, by
        rcases n with _ | n
        · rw [pow_zero, mul_one] at hn
          exact (hs (hq.1.2 hn)).elim
        · rw [mul_pow, pow_succ s, mul_assoc]
          exact I.mul_mem_left _ hn⟩
      rw [hI, Ideal.mem_span_singleton] at hsx
      rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _
        (IsLocalization.map_units S (⟨s, hs⟩ : q.primeCompl)), ← map_mul, Ideal.mem_span_singleton]
      exact map_dvd _ hsx
    · rw [Ideal.span_singleton_le_iff_mem, ← Localization.AtPrime.map_eq_maximalIdeal]
      refine Ideal.mem_map_of_mem _ (hq.1.2 ?_)
      exact Ideal.mem_map_of_mem _ (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π)
  let z : S := algebraMap A S c
  by_cases hz : z = 0
  · left
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl S c).mp hz
    exact ⟨s, s.2, hs⟩
  right
  have hk : ∃ k, z ∉ IsLocalRing.maximalIdeal S ^ k := by
    by_contra! h
    have := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal S)
      (Ideal.IsPrime.ne_top inferInstance)
    exact hz ((Submodule.mem_bot S).mp (this ▸ (Submodule.mem_iInf _).mpr h))
  classical
  obtain ⟨k, hk'⟩ : ∃ k, Nat.find hk = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h ↦ by
      have := Nat.find_spec hk
      rw [h, pow_zero, Ideal.one_eq_top] at this
      exact this Submodule.mem_top
  have h₁ : z ∈ IsLocalRing.maximalIdeal S ^ k := by
    by_contra h
    exact absurd (Nat.find_min' hk h) (by omega)
  have h₂ : z ∉ IsLocalRing.maximalIdeal S ^ (k + 1) := by
    rw [← hk']
    exact Nat.find_spec hk
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h₁ h₂
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨⟨t, s⟩, hts⟩ := IsLocalization.surj q.primeCompl u
  have ht : t ∉ q := fun ht ↦ h₂ <| by
    have : algebraMap A S t ∈ IsLocalRing.maximalIdeal S := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ht
    have hsu := IsLocalization.map_units S s
    rw [← hts, Ideal.mul_unit_mem_iff_mem _ hsu, hmax, Ideal.mem_span_singleton] at this
    rw [hu, pow_succ]
    exact mul_dvd_mul_left _ this
  have h : algebraMap A S (s * c) = algebraMap A S (t * algebraMap R A (π ^ k)) := by
    have hu' : algebraMap A S c = _ := hu
    rw [map_mul, map_mul, hu', ← hts, map_pow, map_pow]
    ring
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists q.primeCompl S).mp h
  exact ⟨v * s, (v * s).2, v * t, fun h ↦ (hqp.mem_or_mem h).elim v.2 ht, π ^ k, by
    simpa only [mul_assoc] using hv⟩

/-- Passage from a finite level to the limit. -/
theorem exists_mul_eq_of_smooth_of_isPushout {R W A C : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing W] [IsLocalRing W] [Algebra R W]
    [IsLocalHom (algebraMap R W)] [Module.Flat R W]
    (hrank : ∀ π : R, π ≠ 0 → ∀ w ∈ IsLocalRing.maximalIdeal W, ∃ n, algebraMap R W π ∣ w ^ n)
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] [CommRing C] [Algebra W C] [Algebra A C]
    [Algebra R C] [IsScalarTower R A C] [IsScalarTower R W C] [Algebra.IsPushout R W A C]
    (ξ : Ideal C)
    (hξ : ξ ∈ ((IsLocalRing.maximalIdeal W).map (algebraMap W C)).minimalPrimes) (c : A) :
    (∃ s ∉ ξ, s * algebraMap A C c = 0) ∨
      ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * algebraMap A C c = t * algebraMap W C w := by
  have hξp : ξ.IsPrime := hξ.1.1
  have : Algebra.IsPushout R A W C := Algebra.IsPushout.symm inferInstance
  have : Module.Flat A C := Module.Flat.isBaseChange R A W C (Algebra.IsPushout.out)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hq : ξ.under A ∈ ((IsLocalRing.maximalIdeal R).map (algebraMap R A)).minimalPrimes := by
    refine ⟨⟨?_, ?_⟩, fun p ⟨hp, hle⟩ hpq ↦ ?_⟩
    · exact Ideal.IsPrime.under A ξ
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      have hx' : algebraMap R W x ∈ IsLocalRing.maximalIdeal W :=
        map_nonunit (algebraMap R W) x hx
      rw [Ideal.mem_comap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply R W C]
      exact hξ.1.2 (Ideal.mem_map_of_mem _ hx')
    · obtain ⟨P, hPξ, hP, hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p)
        (q := ξ.under A) ξ hpq
      have hmem : algebraMap W C (algebraMap R W π) ∈ P := by
        have := hle (Ideal.mem_map_of_mem _
          (hπ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self π :
            π ∈ IsLocalRing.maximalIdeal R))
        rw [hPp.over] at this
        rwa [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A C]
      have hWP : (IsLocalRing.maximalIdeal W).map (algebraMap W C) ≤ P := by
        rw [Ideal.map_le_iff_le_comap]
        intro w hw
        obtain ⟨n, d, hd⟩ := hrank π hπ.ne_zero w hw
        refine hP.mem_of_pow_mem n ?_
        rw [← map_pow, hd, map_mul]
        exact P.mul_mem_right _ hmem
      have := hξ.2 ⟨hP, hWP⟩ hPξ
      rw [hPp.over]
      exact Ideal.comap_mono this
  have h (s : A) : s ∉ ξ.under A ↔ algebraMap A C s ∉ ξ := Iff.rfl
  rcases exists_mul_eq_of_smooth_of_isDiscreteValuationRing _ hq c with ⟨s, hs, h0⟩ |
      ⟨s, hs, t, ht, w, hw⟩
  · exact .inl ⟨_, hs, by rw [← map_mul, h0, map_zero]⟩
  · refine .inr ⟨_, hs, _, ht, algebraMap R W w, ?_⟩
    rw [← map_mul, hw, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end SectionConjecture.Standard.CoverSpecialization
