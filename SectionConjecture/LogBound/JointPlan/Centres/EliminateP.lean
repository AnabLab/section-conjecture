import SectionConjecture.LogBound.JointPlan.Centres.MatrixDisplay
import SectionConjecture.LogBound.JointPlan.Centres.RowLevels

/-!
# Eliminating the moving polynomial from the active scalar equation

At any matched jet order the scalar extension reads only the copied
coefficient jets and the remaining scalar inputs (trrank 48–61).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {h d R : ℕ}

namespace RelativeLog

variable {σ ρ : Type} {n : ℕ} (a : RelativeLog σ ρ n h)

private theorem generator_degree (j : Fin h) :
    (∑ l, a.inversePeriods j l • (C (a.log l) - X l) :
      MvPolynomial (Fin h) (Ambient.Space ℂ ρ (n + 1))).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun l _ => (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · unfold X
    refine (totalDegree_monomial_le _ _).trans ?_
    simp

/-- The Lie monomials in the relative polynomial are all indexed by requests. -/
theorem totalDegree_rows (P : Request h d → ℂ) :
    (a.rows (polynomial P)).totalDegree ≤ d := by
  rw [rows, polynomial, map_sum]
  refine totalDegree_finsetSum_le fun μ _ => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ μ.bound)
  refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (μ.exp j) (a.generator_degree j)

/-- Multiply each copied endpoint jet by its Lie monomial. -/
def evalRows : (Request h d → Ambient.Space ℂ ρ (n + 1)) →ₗ[ℂ]
    Ambient.Space ℂ σ (n + 1) where
  toFun t := ∑ μ, a.endpoint (t μ) * ∏ j, a.lie j ^ μ.exp j
  map_add' t t' := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

set_option maxHeartbeats 400000 in
/-- A matched family of endpoint jets evaluates to the full point contribution. -/
theorem substitute_requests (P : Request h d → ℂ)
    (t : Request h d → Ambient.Space ℂ ρ (n + 1))
    (ht : ∀ μ, t μ = (a.rows (polynomial P)).coeff (Finsupp.equivFunOnFinite.symm μ.exp)) :
    a.evalRows t = aeval a.argument (polynomial P) := by
  classical
  let e : Request h d → (Fin h →₀ ℕ) := fun μ => Finsupp.equivFunOnFinite.symm μ.exp
  let q := a.rows (polynomial P)
  have he : Function.Injective e := by
    intro μ ν hμν
    exact Request.ext fun j => by
      simpa [e] using congrArg (fun m : Fin h →₀ ℕ => m j) hμν
  have hs : q.support ⊆ Finset.univ.image e := by
    intro m hm
    have hd := (le_totalDegree hm).trans (a.totalDegree_rows P)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
    refine Finset.mem_image.mpr ⟨⟨fun j => m j, hd⟩, Finset.mem_univ _, ?_⟩
    ext j
    simp [e]
  calc
    a.evalRows t = ∑ m ∈ Finset.univ.image e,
        a.endpoint (q.coeff m) * ∏ j, a.lie j ^ m j := by
      rw [Finset.sum_image he.injOn]
      change (∑ μ, a.endpoint (t μ) * ∏ j, a.lie j ^ μ.exp j) = _
      refine Finset.sum_congr rfl fun μ _ => ?_
      simp [ht, q, e]
    _ = ∑ m ∈ q.support, a.endpoint (q.coeff m) * ∏ j, a.lie j ^ m j := by
      refine (Finset.sum_subset hs fun m _ hm => ?_).symm
      have hz : q.coeff m = 0 := notMem_support_iff.mp hm
      exact mul_eq_zero_of_left ((congrArg a.endpoint hz).trans (map_zero _)) _
    _ = _ := a.substitute_sum (polynomial P)

end RelativeLog

variable {S : MarkedWires.Shape} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} (E : Extension b)

/-- The contribution of the duplicate input, as a linear map on the parameters.
Only the D coordinate is used by this map. -/
def copiedRowJet (i : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
  LinearMap.mulLeft ℂ (E.ramp i).val ∘ₗ (A.pointMap i).toLinearMap ∘ₗ
    (b.relative i).evalRows ∘ₗ rowJets E i

variable (i : Fin R) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
  (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ)

private theorem scalarStepMap_polynomial :
    scalarStepMap E i (Param.mk P 0 0 0 0 0 0) =
      (E.ramp i).val * A.pointMap i (aeval (b.relative i).argument (polynomial P)) := by
  change E.outputChange i (Ambient.taylor (i.val + 1) E.output (Extension.out A 0)) +
    (E.ramp i).val * A.includeJet i (b.effect i P 0 0 0 0) = _
  have hout : Extension.out A 0 = 0 := by simp [Extension.out]
  have hc : JetArc.constantColumn A.jets.pointVariables.α i.val 0 = 0 := by
    simp only [JetArc.constantColumn, map_zero]
    rfl
  have heffect : b.effect i P 0 0 0 0 =
      JetArc.pointColumn (aeval (b.relative i).argument (polynomial P)) := by
    simp [Location.effect, hc]
  rw [hout, map_zero, map_zero, zero_add, heffect]
  simp [HodgeData.includeJet, JetArc.pointColumn]

set_option maxHeartbeats 400000 in
/-- After matching, the scalar row is the sum of the zero-P row and the
copied coefficient contribution. Both summands are evaluated at P = 0. -/
theorem stepMap_of_movingActive (hm : E.movingActive ((i.val : ℤ) + 1) P D) :
    stepMap E i (Param.mk P D I c x n o) =
      (0, (scalarStepMap E i + copiedRowJet E i) (Param.mk 0 D I c x n o)) := by
  have hmatch := hm.1 i rfl
  have he := (b.relative i).substitute_requests P
    (rowJets E i (Param.mk 0 D I c x n o)) hmatch
  refine Prod.ext ((matchMap_eq_zero_iff E i (Param.mk P D I c x n o)).mpr hmatch) ?_
  change scalarStepMap E i (Param.mk P D I c x n o) =
    (scalarStepMap E i + copiedRowJet E i) (Param.mk 0 D I c x n o)
  rw [LinearMap.add_apply]
  have hs : Param.mk (S := S) P D I c x n o =
      Param.mk 0 D I c x n o + Param.mk P 0 0 0 0 0 0 := by
    rw [Param.mk_add]
    simp
  rw [hs, map_add, scalarStepMap_polynomial]
  change _ = _ + (E.ramp i).val * A.pointMap i
    ((b.relative i).evalRows (rowJets E i (Param.mk 0 D I c x n o)))
  rw [he]

/-- At a positive jet step the scalar part of the active reading is the
kernel test on the copied inputs, without a choice of moving lift. -/
theorem Extension.scalarActive_iff_copiedRowJet
    (hm : E.movingActive ((i.val : ℤ) + 1) P D) :
    E.scalarActive ((i.val : ℤ) + 1) P D I c x n o ↔
      (scalarStepMap E i + copiedRowJet E i) (Param.mk 0 D I c x n o) = 0 := by
  have he : scalarStepMap E i (Param.mk P D I c x n o) =
      (scalarStepMap E i + copiedRowJet E i) (Param.mk 0 D I c x n o) :=
    congrArg Prod.snd (stepMap_of_movingActive E i P D I c x n o hm)
  rw [← he, scalarStepMap_eq_zero_iff]
  change E.scalarActive ((i.val : ℤ) + 1) P D I c x n o ↔ E.scalar i P I c x n o
  constructor
  · exact fun h => h.2.1 i rfl
  · intro hs
    refine ⟨E.movingActive_copyStep hm, fun j hj => ?_, fun hR => absurd hR (by omega)⟩
    have hij : j = i := Fin.ext (by omega)
    subst j
    exact hs

end
end SectionConjecture.LogBound.JointPlan.Centres
