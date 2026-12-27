import SectionConjecture.Standard.IdeleClassFormation.UnitComparison
import SectionConjecture.Standard.IdeleClassFormation.UnramifiedUnits
import SectionConjecture.Standard.ValuationConjugate
import SectionConjecture.Standard.ValuationInertia
import SectionConjecture.Standard.InertiaResidueLift
import SectionConjecture.Foundations.FundamentalInequality
import OAI.RingTheory.LogValuation.Extension
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Ramification at finite layers of the extension unramified outside S

Identify inertia for a prime of a number field with the restriction of inertia
for an extension of its valuation ring. As a result the ramification kernel
condition on the top field implies unramifiedness over every smaller number field
at all primes outside S.
-/

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain IsLocalRing PartI
open scoped Pointwise

section Inertia

open IsDedekindDomain.HeightOneSpectrum

variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
  (w : HeightOneSpectrum (𝓞 E)) {σ : Gal(E/F)}

private theorem inertia_preserves_valuation (hσ : σ ∈ w.asIdeal.inertia Gal(E/F)) (x : E) :
    w.valuation E (σ x) = w.valuation E x :=
  valuation_apply_eq_of_asIdeal_eq_smul σ
    (MulAction.mem_stabilizer_iff.mp (Ideal.inertia_le_stabilizer w.asIdeal hσ)).symm x

/-- Inertia at a prime acts trivially modulo the maximal ideal even on elements
that are only integral at that prime. -/
theorem valuation_sub_lt_one_of_mem_inertia (hσ : σ ∈ w.asIdeal.inertia Gal(E/F))
    (x : E) (hx : w.valuation E x ≤ 1) : w.valuation E (σ x - x) < 1 := by
  have move (a : 𝓞 E) : w.valuation E (σ a - a) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := E) (σ • a - a)).mpr ((Ideal.mem_inertia.mp hσ) a)
    exact h
  obtain ⟨a, ⟨b, hw⟩, ha⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  change x * (b : E) = (a : E) at ha
  have h1 : w.valuation E (σ b) = 1 := by
    rw [inertia_preserves_valuation w hσ]
    exact w.valuation_eq_one_iff_notMem.mpr hw
  have he : σ b * (σ x - x) = (σ a - a) - (σ b - b) * x := by
    rw [← ha, map_mul]
    ring
  suffices w.valuation E (σ b * (σ x - x)) < 1 by rwa [map_mul, h1, one_mul] at this
  rw [he]
  apply (w.valuation E).map_sub_lt (move a)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hx) (move b)

variable {L : Type} [Field L] [Algebra E L] {W : ValuationSubring L}

private theorem valuation_lt_one_iff_nonunit
    (hW : W.comap (algebraMap E L) = (w.valuation E).valuationSubring) {x : E} :
    w.valuation E x < 1 ↔ algebraMap E L x ∈ W.nonunits := by
  rw [← FundamentalInequality.mem_nonunits_comap, hW, ValuationSubring.mem_nonunits_iff]
  exact (w.valuation E).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one

/-- The residue characteristic of an extension of a place away from S
is outside S. -/
theorem ringChar_notMem_of_away (S : Finset ℕ) (hw : w ∉ placesAboveS E S)
    (hW : W.comap (algebraMap E L) = (w.valuation E).valuationSubring) :
    ringChar (ResidueField W) ∉ S := by
  let v := w.under (𝓞 ℚ)
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : p.Prime := Rat.HeightOneSpectrum.prime_natGenerator v
  have hmem : (p : 𝓞 E) ∈ w.asIdeal := by
    have h : (p : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [← Ideal.span_singleton_le_iff_mem]
      exact le_of_eq (by
        simpa only [Rat.HeightOneSpectrum.absNorm_asIdeal] using
          Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal)
    change algebraMap (𝓞 ℚ) (𝓞 E) (p : 𝓞 ℚ) ∈ w.asIdeal at h
    rwa [map_natCast] at h
  have he : ringChar (ResidueField W) = p := by
    apply CharP.ringChar_of_prime_eq_zero hp
    rw [← map_natCast (residue W), residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff]
    have h := (valuation_lt_one_iff_nonunit w hW).mp
      ((w.valuation_lt_one_iff_mem (K := E) (p : 𝓞 E)).mpr hmem)
    simpa using h
  rw [he]
  exact fun h ↦ hw (Ideal.IsPrime.prod_mem_iff.mpr ⟨p, Finset.mem_filter.mpr ⟨h, hp⟩, hmem⟩)

end Inertia

variable {K L : Type} [Field K] [Field L] [NumberField K] [Algebra K L] [IsAlgClosure K L]
  (E : IntermediateField K L) [NumberField E]

/-- Lift the inertia action on a number field to the chosen prolongation of the prime
to the algebraic closure. The layer E need not be normal over K. -/
theorem lift_prime_inertia (w : HeightOneSpectrum (𝓞 E))
    (W : ValuationSubring L) (hW : W.comap (algebraMap E L) = (w.valuation E).valuationSubring)
    (σ : Gal(E/K)) (hσ : σ ∈ w.asIdeal.inertia Gal(E/K)) :
    ∃ τ ∈ W.inertiaSubgroup K, ∀ x : E, (τ : Gal(L/K)) (x : L) = σ x := by
  let g := σ.liftNormal L
  have hg (x : E) : g (x : L) = σ x := σ.liftNormal_commutes L x
  have hgW (z : L) : g z ∈ W ↔ z ∈ g⁻¹ • W := by
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
  have hcomap : W.comap (algebraMap E L) = (g⁻¹ • W).comap (algebraMap E L) := by
    ext x
    change (x : L) ∈ W ↔ (x : L) ∈ g⁻¹ • W
    rw [← hgW, hg]
    change x ∈ W.comap (algebraMap E L) ↔ σ x ∈ W.comap (algebraMap E L)
    rw [hW, Valuation.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff,
      inertia_preserves_valuation w hσ]
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_comap_eq hcomap
  let d : Gal(L/K) := g * ρ.restrictScalars K
  have hd (x : E) : d (x : L) = σ x := by
    change g (ρ (algebraMap E L x)) = _
    rw [ρ.commutes]
    exact hg x
  have hdW : d ∈ W.decompositionSubgroup K := by
    apply InertiaFieldUnramified.mem_decompositionSubgroup_of_forall_iff
    intro z
    change g (ρ z) ∈ W ↔ z ∈ W
    rw [hgW, ← hρ, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  obtain ⟨τ, hτ, hτd⟩ := exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup E W d hdW
    fun z hz hzW ↦ by
      let x : E := ⟨z, hz⟩
      have hx : x ∈ W.comap (algebraMap E L) := hzW
      rw [hW, Valuation.mem_valuationSubring_iff] at hx
      have h := (valuation_lt_one_iff_nonunit w hW).mp
        (valuation_sub_lt_one_of_mem_inertia w hσ x hx)
      rw [map_sub] at h
      change d (x : L) - (x : L) ∈ W.nonunits
      rw [hd]
      exact h
  refine ⟨τ, hτ, fun x ↦ ?_⟩
  have h := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτd x x.2
  rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at h
  exact h.trans (hd x)

/-- A finite Galois extension E/F inside a layer fixed by inertia outside S is
unramified at every prime away from S, even if F/K is not normal. -/
theorem isUnramifiedAt_of_ramKernel_le (S : Finset ℕ)
    (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    [IsGalois F E] (hE : ramKernel K L S ≤ E.fixingSubgroup)
    (w : HeightOneSpectrum (𝓞 E)) (hw : w.under (𝓞 F) ∉ placesAboveS F S) :
    Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := by
  have hw' : w ∉ placesAboveS E S := by
    rw [← primesAbove_placesAboveS F S E, HeightOneSpectrum.mem_primesAbove_iff]
    exact hw
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension
    (w.valuation E).valuationSubring (algebraMap E L)
  rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot, eq_bot_iff]
  intro σ hσ
  obtain ⟨τ, hτ, hτσ⟩ := lift_prime_inertia E w W hW (σ.restrictScalars K)
    (Ideal.mem_inertia.mpr fun x ↦ Ideal.mem_inertia.mp hσ x)
  have hfix : (τ : Gal(L/K)) ∈ E.fixingSubgroup :=
    hE (Subgroup.le_topologicalClosure _ <| Subgroup.subset_normalClosure
      ⟨W, ringChar_notMem_of_away w S hw' hW, τ, hτ, rfl⟩)
  rw [Subgroup.mem_bot]
  exact AlgEquiv.ext fun x ↦ Subtype.ext ((hτσ x).symm.trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix x x.2))

open CategoryTheory Limits TauCeti
open scoped AdicCompletionExtension

/-- The product of the local units outside S has zero positive cohomology in
every finite Galois layer E/F of the maximal extension unramified outside S. -/
theorem isZero_groupCohomology_unitsOutside_of_ramKernel_le (S : Finset ℕ)
    (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    [IsGalois F E] (hE : ramKernel K L S ≤ E.fixingSubgroup) (n : ℕ) [NeZero n] :
    IsZero (groupCohomology (Rep.Pointwise.pi fun v :
      {v : HeightOneSpectrum (𝓞 F) // v ∉ placesAboveS F S} ↦
        semilocalIntegralUnitsRep E v.1) n) :=
  isZero_groupCohomology_unitsOutside (isUnramifiedAt_of_ramKernel_le E S F hE) n

end SectionConjecture.Standard
