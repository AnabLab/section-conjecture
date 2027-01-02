import SectionConjecture.Foundations.GaussValuation
import SectionConjecture.Phase2.NodeAnnulusExpansion

/-!
# Taylor bounds from the special fibre

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*, the
constant term at a is controlled by its prescribed factor. The two
residue conditions control the linear term and the unit term.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial IsLocalRing

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- The lifted polynomials satisfy the outer Taylor bounds as soon as the
derivative of P vanishes and B is nonzero at the chosen point in reduction. -/
theorem OuterExpansion.of_residue (W : ValuationSubring L) {q : ℕ} (hq : 2 ≤ q) :
    let U := W.comap (algebraMap K L)
    ∀ (u a : U) (P B : U[X]), (∃ e : U, P.eval a = u ^ (q - 1) * e) →
      residue U (P.derivative.eval a) = 0 → residue U (B.eval a) ≠ 0 →
      OuterExpansion W (U.subtype u ^ q) (U.subtype a) (P.map U.subtype) (B.map U.subtype) := by
  intro U u a P B
  rintro ⟨e, hP⟩ hlin hunit
  have hle (x : U) : W.valuation (algebraMap K L (U.subtype x)) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr x.property
  have hlt (x : U) : residue U x = 0 ↔ W.valuation (algebraMap K L (U.subtype x)) < 1 :=
    (residue_eq_zero_iff x).trans
      (FundamentalInequality.mem_maximalIdeal_comap_iff (F := K) (w := W) x)
  have hint (F : U[X]) (n : ℕ) :
      W.valuation (algebraMap K L ((taylor (U.subtype a) (F.map U.subtype)).coeff n)) ≤ 1 := by
    rw [← map_taylor, coeff_map]
    exact hle _
  refine ⟨?_, ?_, ?_, hint P, hint B⟩
  · simp only [eval_map_apply, hP, map_mul, map_pow, mul_pow, ← pow_mul]
    refine (mul_le_of_le_one_right' (pow_le_one₀ zero_le (hle e))).trans ?_
    exact pow_le_pow_right_of_le_one' (hle u) (by omega)
  · rw [derivative_map, eval_map_apply]
    exact (hlt _).mp hlin
  · rw [eval_map_apply]
    exact le_antisymm (hle _) (not_lt.mp (mt (hlt _).mpr hunit))

end SectionConjecture.Phase2.NodeAnnulus
