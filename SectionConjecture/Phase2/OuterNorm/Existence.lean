import SectionConjecture.Phase2.NodeAnnulusNormClass
import SectionConjecture.Phase2.OuterNorm.GenericSolution
import SectionConjecture.Phase2.OuterNorm.Lift
import SectionConjecture.Phase2.OuterNorm.OrdinaryNodes
import SectionConjecture.Phase2.OuterNorm.Taylor
import SectionConjecture.Standard.SylowValuation

/-!
# The outer norm at an odd exponent

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*.
Apply the divided norm construction to the roots of `1 + X^ℓ`.
Its special solution is isolated even at the residue characteristic.
The lift supplies the required polynomial identity and Taylor estimates.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
  [Algebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] [IsAlgClosed K] [Algebra K L]

omit [Algebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] in
/-- Extract a root of the small parameter which still reduces to zero. -/
private theorem exists_small_root (W : ValuationSubring L)
    {α : K} (hα : W.valuation (algebraMap K L α) < 1) {q : ℕ} (hq : 0 < q) :
    let U := W.comap (algebraMap K L)
    ∃ u : U, U.subtype u ^ q = α ∧ residue U u = 0 := by
  intro U
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq α hq
  have h : W.valuation (algebraMap K L v) < 1 := by
    by_contra! h
    apply hα.not_ge
    rw [← hv, _root_.map_pow, _root_.map_pow]
    exact one_le_pow₀ h
  let u : U := ⟨v, (W.valuation_le_one_iff _).mp h.le⟩
  exact ⟨u, hv, (residue_eq_zero_iff u).mpr
    ((FundamentalInequality.mem_maximalIdeal_comap_iff u).mpr h)⟩

/-- Construct the outer norm with exponent q and degree parameter ℓ−1.
Only ℓ needs to be nonzero in the residue field. -/
theorem exists_norm (W : ValuationSubring L)
    (hW : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → algebraMap K L (algebraMap ℚ_[p] K z) ∈ W)
    (hp : (p : L)⁻¹ ∉ W) {ℓ q : ℕ} (hℓ : 2 < ℓ) (hunit : W.valuation (ℓ : L) = 1)
    (hq : 2 < q) {α η : K} (hα : W.valuation (algebraMap K L α) < 1)
    (hη : η ^ ℓ = -1) : NodeAnnulus.HasOuterNorm W α η ℓ q := by
  let U := W.comap (algebraMap K L)
  have : IsAlgClosed (ResidueField U) := Standard.SylowValuation.isAlgClosed_residueField U
  have hp' : (p : K)⁻¹ ∉ U := by
    intro h
    apply hp
    change algebraMap K L (p : K)⁻¹ ∈ W at h
    rwa [map_inv₀, _root_.map_natCast] at h
  have hℓ' : residue U (ℓ : U) ≠ 0 := by
    intro h
    have ht := (FundamentalInequality.mem_maximalIdeal_comap_iff (w := W)
      (F := K) (ℓ : U)).mp ((residue_eq_zero_iff _).mp h)
    have he : ((ℓ : U) : K) = ℓ := _root_.map_natCast U.subtype ℓ
    rw [he, _root_.map_natCast, hunit] at ht
    exact lt_irrefl _ ht
  obtain ⟨u, hu, hu0⟩ := exists_small_root W hα (show 0 < q by omega)
  obtain ⟨a, b, D, ha, hab, _, hd, hfac, S, has, hbs, hS, hD⟩ :=
    exists_ordinary_nodes U hℓ.le hℓ' hη
  let d := ℓ - 2
  let n := q - 2 + q * d
  obtain ⟨f, s, hf, hz, hsa, hsb, h⟩ := exists_lift U hW hp' hq (show n = q - 2 + q * d from rfl)
    u a b D hu0 hab S has hbs hS hD
  obtain ⟨P, B, H, heq, hcop, htr, hdeg, hH, hP, hlin, hB⟩ :=
    Unknowns.generic_solution (residue U) U.subtype Subtype.val_injective hq
      (Nat.sub_pos_of_lt hℓ) rfl hu0 hsa hsb hd hfac h hf hz
  have hexp := NodeAnnulus.OuterExpansion.of_residue (K := K) W hq.le u a P B hP hlin hB
  change U.subtype a = η at ha
  change U.subtype u ^ q = α at hu
  rw [hu, ha] at hexp
  rw [hu] at heq
  exact ⟨q, d + 1, P.map U.subtype, B.map U.subtype, H, dvd_refl _, by omega, heq, hcop,
    htr, hdeg, hH, hexp⟩

end SectionConjecture.Phase2.OuterNorm
