import SectionConjecture.LogBound.LocalTaylor.Data

/-!
# Collecting products over the same finite group

Lemma 21.5 (`lem:fixD`). The number of group elements stays
fixed even if the two mode matrices have many entries.
-/

open Matrix

namespace SectionConjecture.LogBound.LocalTaylor

noncomputable section

open OAI.NumberTheory.Transcendence
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Kronecker

variable {X Γ Z : Type} [DecidableEq X] [Group Γ] [Fintype Γ]
  {ρ : Γ →* Equiv.Perm X}

variable [Fintype X] [Fintype Z] [UltrametricAbsoluteValue ℂ]

/-- Lemma 21.5 (`lem:fixD`), last paragraph. Collect at the product
group element. For input coefficients B and C the coefficient at g
is the sum of B(h) C(h⁻¹g) over h. Use `Equiv.pmat_mul_perm`,
`Matrix.mul_kronecker_mul` and `EntrywiseNormBound.sum_same`.
No factor depending on the size of the group enters the bound. -/
theorem Collected.mul {A B : Matrix (X × Z) (X × Z) ℂ}
    (ha : Collected ρ A) (hb : Collected ρ B) :
    Collected ρ (A * B) := by
  sorry

end
end SectionConjecture.LogBound.LocalTaylor
