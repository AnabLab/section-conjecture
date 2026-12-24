import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.RamificationGroup
import SectionConjecture.Standard.DecompositionResidue

/-!
# Lifting automorphisms of residue fields to inertia

For an intermediate field `E` of `L/K`, an element of the decomposition group of a valuation
ring `W` of `L` that acts trivially on the residue field of `W ∩ E` agrees with an element
of the inertia group of `W` up to an automorphism fixing `E`.
-/

namespace SectionConjecture.Standard

open ValuationSubring

/-- **Standard result.** Let `L` be an algebraic closure of a field `K` of characteristic
zero, `E` an intermediate field, and `W` a valuation ring of `L`. The decomposition group of
`W` in `Gal(L/E)` maps onto the automorphisms of the residue field `κ(W)` over `κ(W ∩ E)`
(N. Bourbaki, *Commutative Algebra*, Chapter V, §2, no. 2, Theorem 2 and no. 3,
Proposition 6, for the integral closure of `W ∩ E` in `L`, localized at the centre of `W`).
So an element `τ` of the decomposition group of `W` over `K` that acts trivially on
`κ(W ∩ E)` is `τ' ρ` with `τ'` in the inertia group of `W` and `ρ ∈ Gal(L/E)`.

Searched Mathlib, openai/math and the other pinned dependencies. Mathlib's
`Ideal.Quotient.stabilizerHom_surjective_of_profinite` is the surjectivity for an integral
extension `B/A` with `A = B^G`, stated for prime ideals of `B`; the statement for valuation
rings of `L` is not there. -/
theorem exists_mem_inertiaSubgroup_inv_mul_mem_fixingSubgroup {K L : Type} [Field K]
    [CharZero K] [Field L] [Algebra K L] [IsAlgClosure K L] (E : IntermediateField K L)
    (W : ValuationSubring L) (τ : L ≃ₐ[K] L) (hτ : τ ∈ decompositionSubgroup K W)
    (h : ∀ x ∈ E, x ∈ W → τ x - x ∈ W.nonunits) :
    ∃ τ' ∈ inertiaSubgroup K W, τ⁻¹ * (τ' : L ≃ₐ[K] L) ∈ E.fixingSubgroup := by
  set τD : decompositionSubgroup K W := ⟨τ, hτ⟩
  set φ := MulSemiringAction.toRingAut (decompositionSubgroup K W)
    (IsLocalRing.ResidueField W) τD⁻¹
  have hφ (a : E) (ha : algebraMap E L a ∈ W) :
      φ (IsLocalRing.residue W ⟨_, ha⟩) = IsLocalRing.residue W ⟨_, ha⟩ := by
    change τD⁻¹ • IsLocalRing.residue W ⟨_, ha⟩ = _
    rw [inv_smul_eq_iff, ← IsLocalRing.ResidueField.residue_smul]
    refine (Ideal.Quotient.eq.mpr ?_).symm
    rw [← ValuationSubring.coe_mem_nonunits_iff]
    exact h a a.2 ha
  obtain ⟨ρ, hρW, hρres⟩ := exists_galois_residue_eq W φ hφ
  set ρK : L ≃ₐ[K] L := ρ.restrictScalars K
  have hρK : ρK ∈ decompositionSubgroup K W := restrictScalars_mem_decompositionSubgroup K hρW
  refine ⟨τD * ⟨ρK, hρK⟩, ?_, ?_⟩
  · refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_)
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective r
    change (τD * ⟨ρK, hρK⟩) • IsLocalRing.residue W ⟨x, hx⟩ = IsLocalRing.residue W ⟨x, hx⟩
    rw [mul_smul, ← IsLocalRing.ResidueField.residue_smul]
    have hρx : ρ x ∈ W := (hρW x).mpr hx
    have hsmul : (⟨ρK, hρK⟩ : decompositionSubgroup K W) • (⟨x, hx⟩ : W) = ⟨ρ x, hρx⟩ := rfl
    rw [hsmul, hρres x hx hρx]
    exact smul_inv_smul τD (IsLocalRing.residue W ⟨x, hx⟩)
  · rw [Subgroup.coe_mul, inv_mul_cancel_left, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx ↦ ρ.commutes ⟨x, hx⟩

end SectionConjecture.Standard
