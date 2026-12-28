import SectionConjecture.LogBound.JointPlan.Centres.BoundedOutput

/-!
# Polynomial output of a scalar multiplier

The representative of a multiplier jet through order j has degree at most j.
Its product with a degree < R input fits the full output register, including
the centred degrees above the jet order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

namespace Outputs

variable (A : HodgeData S H)

/-- Read the coefficients on the actual output columns. -/
def readPoly : MvPolynomial A.outputVariables.α ℂ →ₗ[ℂ] (S.output.α → ℂ) :=
  LinearMap.pi fun j => MvPolynomial.lcoeff ℂ (A.outputColumns j).val

theorem readPoly_apply (p : MvPolynomial A.outputVariables.α ℂ) (j : S.output.α) :
    readPoly A p j = p.coeff (A.outputColumns j).val := rfl

theorem readPoly_out (o : S.output.α → ℂ) : readPoly A (Extension.out A o) = o :=
  funext (coeff_out A o)

/-- A polynomial of degree below the output cutoff is retained in full. -/
theorem out_readPoly (p : MvPolynomial A.outputVariables.α ℂ) (hp : p.totalDegree < 2 * R - 1) :
    Extension.out A (readPoly A p) = p := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : m.degree < 2 * R - 1
  · simpa only [readPoly_apply, Equiv.apply_symm_apply] using
      coeff_out A (readPoly A p) (A.outputColumns.symm ⟨m, hm⟩)
  · have hhigh : 2 * R - 1 ≤ m.sum (fun _ e => e) := le_of_not_gt hm
    have ho := totalDegree_out_lt A A.order_pos (readPoly A p)
    rw [coeff_eq_zero_of_totalDegree_lt (ho.trans_le hhigh),
      coeff_eq_zero_of_totalDegree_lt (hp.trans_le hhigh)]

end Outputs

variable {A : HodgeData S H} {arc : Bool} {b : Location A arc}
  (E : Extension b) (j : Fin R)

theorem outJet_readPoly (p : MvPolynomial A.outputVariables.α ℂ)
    (hp : p.totalDegree < 2 * R - 1) :
    outJet E j (Param.pure (Outputs.readPoly A p)) =
      E.outputChange j (Ambient.taylor (j.val + 1) E.output p) := by
  change E.outputChange j (Ambient.taylor (j.val + 1) E.output
    (Extension.out A (Outputs.readPoly A p))) = _
  rw [Outputs.out_readPoly A p hp]

variable (y : Ambient.Space ℂ A.outputVariables.α (j.val + 1))

/-- Translating the canonical representative back to the output coordinates
does not increase its degree. -/
theorem totalDegree_outJetSection :
    (Extension.out A (outJetSection E j y)).totalDegree ≤ j.val := by
  have ht := Extension.totalDegree_shift_le (-E.output)
    (Extension.shift E.output (Extension.out A (outJetSection E j y)))
  rw [Extension.shift_neg_shift] at ht
  refine ht.trans ?_
  change (JetHeight.shift E.output (Extension.out A (outJetSection E j y))).totalDegree ≤ j.val
  rw [outJetSection_shift]
  refine totalDegree_finsetSum_le fun m _ => (totalDegree_smul_le _ _).trans ?_
  exact (totalDegree_monomial_le _ _).trans (Nat.le_of_lt_succ m.prop)

/-- Multiply the lifted scalar multiplier by the entire input polynomial
before taking output coordinates. The full product has degree at most 2R−2. -/
theorem outJet_readPoly_mul (p : MvPolynomial A.outputVariables.α ℂ) (hp : p.totalDegree ≤ R - 1) :
    outJet E j (Param.pure (Outputs.readPoly A ((Extension.out A (outJetSection E j y)) * p))) =
      y * E.outputChange j (Ambient.taylor (j.val + 1) E.output p) := by
  have hd : (Extension.out A (outJetSection E j y) * p).totalDegree < 2 * R - 1 := by
    refine (totalDegree_mul _ _).trans_lt ?_
    have := totalDegree_outJetSection E j y
    omega
  have hy : E.outputChange j (Ambient.taylor (j.val + 1) E.output
      (Extension.out A (outJetSection E j y))) = y :=
    outJet_outJetSection E j y
  rw [outJet_readPoly E j _ hd, map_mul, map_mul, hy]

end
end SectionConjecture.LogBound.JointPlan.Centres
