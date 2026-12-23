import SectionConjecture.LogBound.Markings.Constants
import SectionConjecture.LogBound.Markings.Degree

/-!
# Degree formula for the marked component in Proposition 12.1

For the marked field J over the arithmetic graph L and the field C
of relative constants, the identity reads

    [C : ℚ] [J : C(t)] = [E : ℚ] [L : E(t)] |H|.

Here E is fixed and C can vary. No bound on [C : E] is needed.
-/

open IntermediateField Module SAV

namespace SectionConjecture.LogBound.Marking.Generic.Charts

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} {h n : ℕ}
  {D : Generic A L h n} (B : D.Charts)

/-- J viewed over the fixed field of definition. -/
abbrev total : IntermediateField F K := B.marked.restrictScalars F

/-- Full field of constants of the marked component. -/
abbrev constants := Constants.field B.total

theorem le_total : L ≤ B.total := by
  rw [total, marked, restrictScalars_adjoin_eq_sup]
  exact le_sup_left

variable [CharZero F] [IsAlgClosed K] [NeZero n]

theorem label_degree : L.relfinrank B.total = Nat.card D.H := by
  rw [relfinrank_eq_finrank_of_le B.le_total]
  exact B.degree

variable {E : IntermediateField F K} {x : ι → K}

/-- Degree over the parameter field of the unmarked graph, multiplied
by the full label count. -/
theorem total_degree (hl : E ⊔ adjoin F (Set.range x) ≤ L) :
    (E ⊔ adjoin F (Set.range x)).relfinrank B.total =
      (E ⊔ adjoin F (Set.range x)).relfinrank L * Nat.card D.H := by
  rw [← B.label_degree, relfinrank_mul_relfinrank hl B.le_total]

/-- Degree over the parameters after extending the constants to C. -/
def geometricDegree (x : ι → K) :=
  (B.constants ⊔ adjoin F (Set.range x)).relfinrank B.total

variable [FiniteDimensional F E]

theorem finite_geometric (hx : AlgebraicIndependent F x)
    (hl : E ⊔ adjoin F (Set.range x) ≤ L)
    (hd : 0 < (E ⊔ adjoin F (Set.range x)).relfinrank L) :
    FiniteDimensional F B.constants ∧ 0 < B.geometricDegree x := by
  apply Constants.finite hx (hl.trans B.le_total)
  rw [B.total_degree hl]
  exact Nat.mul_pos hd Nat.card_pos

variable [CharZero K]

/-- This supplies the degree required in `Marking.Component` for a
model with the specified geometric function field. -/
theorem geometric_degree (hx : AlgebraicIndependent F x)
    (hl : E ⊔ adjoin F (Set.range x) ≤ L) :
    finrank ℚ B.constants * B.geometricDegree x =
      finrank ℚ E * (E ⊔ adjoin F (Set.range x)).relfinrank L * Nat.card D.H := by
  rw [← finrank_mul_finrank ℚ F B.constants, ← finrank_mul_finrank ℚ F E,
    mul_assoc, geometricDegree, Constants.factor hx (hl.trans B.le_total),
    B.total_degree hl]
  simp only [mul_assoc]

end
end SectionConjecture.LogBound.Marking.Generic.Charts
