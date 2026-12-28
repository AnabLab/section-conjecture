import SectionConjecture.LogBound.JointPlan.Centres.ScalarShear

/-!
# A criterion for a prescribed scalar shear

A correction solving the highest jet equation makes the residual
parameter satisfy every lower scalar equation. Comparing its output
with the existing correction on the given moving lift is sufficient,
even when that lift only satisfies the matching equations at a lower order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {b : Location A arc} (E : Extension b)

set_option maxHeartbeats 400000 in
/-- Any input-dependent correction solving the order R equation gives
the scalar reading on the entire zero-P chart, conditional on the moving lift. -/
theorem scalarShear_of_top
    (down : ∀ i j : Fin R, i < j → ∀ q : Param S h d R → ℂ, Param.P q = 0 →
      (scalarStepMap E j + copiedRowJet E j) q = 0 →
      (scalarStepMap E i + copiedRowJet E i) q = 0)
    (C : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ)) (hC : ∀ o, C (Param.pure o) = 0)
    (j : Fin R) (hj : j.val + 1 = R)
    (top : ∀ q : Param S h d R → ℂ, Param.P q = 0 →
      outJet E j (Param.pure (C q)) = (scalarStepMap E j + copiedRowJet E j) q - outJet E j q) :
    ∀ k P D I c x n o, E.movingActive k P D →
      (E.scalarActive k P D I c x n o ↔
        Param.outputShear C hC (Param.mk 0 D I c x n o) ∈ dormantBox E k) := by
  obtain ⟨B, hB, old⟩ := exists_scalarCorrection E down
  intro k P D I c x n o hm
  have split : E.movingDormant k 0 D := ⟨Submodule.zero_mem _, E.movingActive_copyStep hm⟩
  rw [Param.outputShear_mk, mem_dormantBox, Param.P_mk, Param.D_mk, Param.I_mk, Param.c_mk,
    Param.x_mk, Param.n_mk, Param.output_mk, E.dormant_iff, and_iff_right split,
    old k P D I c x n o hm]
  unfold Extension.scalarDormant
  refine and_congr_right fun _ => and_congr_right fun keep => ?_
  let q : Param S h d R → ℂ := Param.mk 0 D I c x n o
  change E.outputStep k (o + B q) ↔ E.outputStep k (o + C q)
  by_cases high : (R : ℤ) < k
  · obtain ⟨hI, hc, hx, hn⟩ := keep high
    have hq : q = Param.pure o := by
      unfold q
      rw [(hm.2 high).2, hI, hc, hx, hn] <;> rfl
    rw [hq, hB, hC]
  let r : Param S h d R → ℂ := Param.mk 0 D I c x n (-C q)
  have er : r + Param.pure (C q + o) = q := by
    change Param.mk (S := S) 0 D I c x n (-C q) + Param.mk 0 0 0 0 0 0 (C q + o) = q
    rw [Param.mk_add]
    simp only [q, add_zero, neg_add_cancel_left]
  have same (L : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ))
      (hL : ∀ w, L (Param.pure w) = 0) : L r = L q := by
    simpa only [map_add, hL, add_zero] using congrArg L er
  have ho : outJet E j r = -outJet E j (Param.pure (C q)) := by
    rw [← map_neg, ← map_neg] <;> rfl
  have zero : (scalarStepMap E j + copiedRowJet E j) r = 0 := by
    rw [sub_eq_iff_eq_add.mp (top r rfl).symm, same C hC, ho, add_neg_cancel]
  have residual : E.scalarActive k P D I c x n (-C q) := by
    refine ⟨E.movingActive_copyStep hm, ?_, fun hr => (high hr).elim⟩
    intro i hi
    have hi' : (scalarStepMap E i + copiedRowJet E i) r = 0 := by
      have hij : i ≤ j := by change i.val ≤ j.val; omega
      rcases hij.eq_or_lt with e | lt
      · subst i
        exact zero
      · exact down i j lt r rfl zero
    have hmi : E.movingActive ((i.val : ℤ) + 1) P D := hi ▸ hm
    exact ((E.scalarActive_iff_copiedRowJet i P D I c x n (-C q) hmi).mpr hi').2.1 i rfl
  have diff := ((old k P D I c x n (-C q) hm).mp residual).2.2
  change E.outputStep k (-C q + B r) at diff
  rw [same B hB] at diff
  rw [← mem_outputSub A E, ← mem_outputSub A E,
    show o + B q = (o + C q) + (-C q + B q) by abel]
  exact (outputSub A E.output k).add_mem_iff_left diff

end SectionConjecture.LogBound.JointPlan.Centres
