import SectionConjecture.LogBound.JointPlan.Centres.OutputPolynomial
import SectionConjecture.LogBound.JointPlan.Centres.EliminateP
import SectionConjecture.LogBound.JointPlan.Centres.LogExtension

/-!
# Lifting the multiplier before multiplying by the copied polynomial

In the extension of trrank 134–144, lift each output multiplier to a
polynomial of degree below R, then multiply by the whole endpoint
polynomial. The result still fits in the output of degree below 2R−1.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {b : Location A arc}
    (E : Extension b) (i : Fin R)

namespace Location

/-- The endpoint Taylor algebra is the subalgebra on the named torus coordinates. -/
theorem endpoint_taylor (b : Location A arc) (L : A.outputVariables.α → ℂ)
    (p : MvPolynomial (Fin h) ℂ) :
    A.pointMap i ((b.relative i).endpoint (Ambient.taylor (i.val + 1) (L ∘ A.endpointSlot) p)) =
      Ambient.taylor (i.val + 1) L (rename A.endpointSlot p) := by
  have hd (j : Fin h) :
      A.pointMap i ((b.relative i).endpoint (Ambient.delta ℂ (Fin h) (i.val + 1) j)) =
        Ambient.delta ℂ A.outputVariables.α (i.val + 1) (A.endpointSlot j) := by
    have he : (b.relative i).endpoint (Ambient.delta ℂ (Fin h) (i.val + 1) j) =
        Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1) (A.jets.torusAndLie (.inl j)) :=
      aeval_X (fun k => Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1)
        (A.jets.torusAndLie (.inl k))) j
    rw [he]
    exact aeval_X (fun k => Ambient.delta ℂ A.outputVariables.α (i.val + 1)
      (A.outputCoordinates (.inl k))) (A.jets.torusAndLie (.inl j))
  simp only [Ambient.taylor, comp_aeval_apply, aeval_rename]
  apply congrArg (fun f => aeval f p)
  funext j
  simp only [Function.comp_apply, Ambient.coord, map_add, AlgHom.commutes, hd]

end Location

/-- The ordinary output multiplier for the copy with label μ. -/
def copiedMultiplier (μ : Request h d) : Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
  (E.ramp i).val * A.pointMap i (∏ l, (b.relative i).lie l ^ μ.exp l)

/-- The polynomial on the assigned subset, in the full output variables. -/
def endpointPolynomial (A : HodgeData S H) (μ : Request h d) :
    (Param S h d R → ℂ) →ₗ[ℂ] MvPolynomial A.outputVariables.α ℂ where
  toFun q := rename A.endpointSlot (Extension.row (Param.D q) μ)
  map_add' q q' := by
    have h : Extension.row (Param.D (q + q')) μ =
        Extension.row (Param.D q) μ + Extension.row (Param.D q') μ := polynomial_add _ _
    rw [h, map_add]
  map_smul' c q := by
    have h : Extension.row (Param.D (c • q)) μ = c • Extension.row (Param.D q) μ :=
      polynomial_smul _ _
    rw [h, map_smul, RingHom.id_apply]

theorem endpointPolynomial_degree (A : HodgeData S H) (μ : Request h d)
    (q : Param S h d R → ℂ) : (endpointPolynomial A μ q).totalDegree ≤ R - 1 :=
  (totalDegree_rename_le A.endpointSlot (Extension.row (Param.D q) μ)).trans
    (totalDegree_polynomial _)

/-- The lift in the original output coordinates, including the centred
terms above order R which are invisible on the matched graph. -/
def multipliedCopy : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ) :=
  ∑ μ : Request h d, Outputs.readPoly A ∘ₗ
    LinearMap.mulLeft ℂ (Extension.out A (outJetSection E i (copiedMultiplier E i μ))) ∘ₗ
    endpointPolynomial A μ

theorem multipliedCopy_pure (o : S.output.α → ℂ) :
    multipliedCopy E i (Param.pure o) = 0 := by
  have hz (μ : Request h d) : endpointPolynomial A μ (Param.pure o) = 0 := by
    change rename A.endpointSlot (Extension.row (0 : Coeff h d R → ℂ) μ) = 0
    simp [Extension.row, polynomial]
  simp only [multipliedCopy, LinearMap.sum_apply, LinearMap.comp_apply, hz, map_zero,
    Finset.sum_const_zero]

namespace Extension

variable (b : Location A arc) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ)
    (u : ∀ i : Fin R, (Ambient.Space ℂ A.outputVariables.α (i.val + 1))ˣ)

local notation "T" => ofTorus b τ y L u

theorem ofTorus_endpointPolynomial (q : Param S h d R → ℂ) (μ : Request h d) :
    (T).outputChange i (Ambient.taylor (i.val + 1) (T).output (endpointPolynomial A μ q)) =
      A.pointMap i ((b.relative i).endpoint (rowJets T i q μ)) := by
  change (T).outputChange i (Ambient.taylor (i.val + 1) L
    (rename A.endpointSlot (row (Param.D q) μ))) =
      A.pointMap i ((b.relative i).endpoint ((T).inputChange i
        (Ambient.taylor (i.val + 1) (L ∘ A.endpointSlot) (row (Param.D q) μ))))
  rw [ofTorus_endpoint, b.endpoint_taylor]

set_option maxHeartbeats 400000 in
/-- At the chosen order the full product solves exactly the copied row jet. -/
theorem ofTorus_multipliedCopy (q : Param S h d R → ℂ) :
    outJet T i (Param.pure (multipliedCopy T i q)) = copiedRowJet T i q := by
  rw [multipliedCopy, LinearMap.sum_apply, map_sum, map_sum]
  change _ = ((T).ramp i).val * A.pointMap i
    (∑ μ : Request h d, (b.relative i).endpoint (rowJets T i q μ) *
      ∏ l, (b.relative i).lie l ^ μ.exp l)
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have sol := outJet_readPoly_mul T i (copiedMultiplier T i μ) (endpointPolynomial A μ q)
    (endpointPolynomial_degree A μ q)
  refine sol.trans ?_
  rw [ofTorus_endpointPolynomial, copiedMultiplier, map_mul, mul_assoc,
    mul_comm (A.pointMap i (∏ l, (b.relative i).lie l ^ μ.exp l))]

end Extension
end SectionConjecture.LogBound.JointPlan.Centres
