import SectionConjecture.Foundations.GaussValuation
import SectionConjecture.Standard.PadicFiniteExtension
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Finite base for lifting a special-fibre solution

In the polynomial construction of §5, `prop:arbitrary-roots`, of *The p-adic
section conjecture*, put the coefficients and representatives of the
prescribed residues in a finite extension. Its valuation ring is a
henselian discrete valuation ring.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.IsolatedSolution

open IsLocalRing FundamentalInequality ValuativeRel

/-- A transcendental residue would give a transcendental element. The
residue map below is the one induced by the embedding of valuation rings. -/
theorem isAlgebraic_residue_of_extension {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L]
    {O : ValuationSubring K} {U : ValuationSubring L}
    (hU : U.comap (algebraMap K L) = O) :
    letI := residueAlgebra hU
    Algebra.IsAlgebraic (ResidueField O) (ResidueField U) := by
  let := residueAlgebra hU
  let : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K L := .of_algebraMap_eq' rfl
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := residue_surjective x
  by_contra ht
  exact GaussValuation.transcendental_of_transcendental_residue hU a.property ht
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (a : L))

variable {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L]

/-- Containing the p-adic integers and excluding the inverse of p
determine the restriction to the p-adic field. -/
theorem padic_mem_iff (U : ValuationSubring L)
    (hU : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] L a ∈ U)
    (hp : (p : L)⁻¹ ∉ U) (x : ℚ_[p]) :
    algebraMap ℚ_[p] L x ∈ U ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun hx ↦ ?_, hU x⟩
  by_contra h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hinv : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (not_le.mp h)
  obtain ⟨u, hu⟩ := (PadicInt.norm_lt_one_iff_dvd ⟨x⁻¹, hinv.le⟩).mp hinv
  have hu' : x⁻¹ = (p : ℚ_[p]) * u := by
    simpa using congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
  have he : (u : ℚ_[p]) * x = (p : ℚ_[p])⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← mul_assoc, ← hu', inv_mul_cancel₀ hx0]
  have hm := mul_mem (hU (u : ℚ_[p]) (PadicInt.norm_le_one u)) hx
  rw [← map_mul, he, map_inv₀, map_natCast] at hm
  exact hp hm

/-- A finite set of coefficients and representatives of residues is
defined over a finite extension to which the isolated-solution lifting
theorem applies. Its residue field has algebraic extension to that of U. -/
theorem exists_finite_padic_base [Algebra.IsAlgebraic ℚ_[p] L]
    (U : ValuationSubring L)
    (hU : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap ℚ_[p] L a ∈ U)
    (hp : (p : L)⁻¹ ∉ U) (S : Set L) (hS : S.Finite) :
    ∃ K : IntermediateField ℚ_[p] L, S ⊆ K ∧ FiniteDimensional ℚ_[p] K ∧
      Algebra.IsAlgebraic K L ∧
      let O := U.comap (algebraMap K L)
      HenselianLocalRing O ∧ IsDiscreteValuationRing O ∧ IsNoetherianRing O ∧
        Ring.KrullDimLE 1 O ∧ maximalIdeal O ≠ ⊥ ∧
        (letI := residueAlgebra (show U.comap (algebraMap K L) = O from rfl)
         Algebra.IsAlgebraic (ResidueField O) (ResidueField U)) := by
  have := hS.to_subtype
  let K := IntermediateField.adjoin ℚ_[p] S
  have hfin : FiniteDimensional ℚ_[p] K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).isIntegral
  have halg : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K
  let O := U.comap (algebraMap K L)
  let Zp : ValuationSubring ℚ_[p] := (ValuativeRel.valuation ℚ_[p]).valuationSubring
  have : HenselianLocalRing Zp := inferInstanceAs (HenselianLocalRing 𝒪[ℚ_[p]])
  have : IsDiscreteValuationRing Zp := inferInstanceAs (IsDiscreteValuationRing 𝒪[ℚ_[p]])
  have hO : O.comap (algebraMap ℚ_[p] K) = Zp := by
    ext x
    change algebraMap K L (algebraMap ℚ_[p] K x) ∈ U ↔
      x ∈ (ValuativeRel.valuation ℚ_[p]).valuationSubring
    rw [← IsScalarTower.algebraMap_apply ℚ_[p] K L,
      Valuation.mem_valuationSubring_iff, ← Valuation.mem_integer_iff,
      Padic.integerRing_eq_subring, PadicInt.mem_subring_iff]
    exact padic_mem_iff U hU hp x
  have hDVR : IsDiscreteValuationRing O := isDiscreteValuationRing_of_comap_eq hO
  have hHensel : HenselianLocalRing O := henselianLocalRing_of_comap_eq hO
  exact ⟨K, IntermediateField.subset_adjoin ℚ_[p] S, hfin, halg, hHensel, hDVR,
    inferInstance, inferInstance, IsDiscreteValuationRing.not_a_field O,
    isAlgebraic_residue_of_extension (show U.comap (algebraMap K L) = O from rfl)⟩

end SectionConjecture.Standard.IsolatedSolution
