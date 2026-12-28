import SectionConjecture.LogBound.JointPlan.Centres.EliminateP

/-!
# A single output correction for the long scalar flag

Lift the input contribution at order R and subtract the corresponding
pure output from the parameter. The residual lies in every earlier
kernel. The same change of basis therefore works at every step.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {A : HodgeData S H} {arc : Bool} {b : Location A arc} (E : Extension b)

namespace Param

variable (C : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ))

/-- Adding an input-dependent correction to the output is invertible. -/
def outputShear (hC : ∀ o, C (pure o) = 0) :
    (Param S h d R → ℂ) ≃ₗ[ℂ] (Param S h d R → ℂ) where
  toFun q := q + pure (C q)
  invFun q := q - pure (C q)
  left_inv q := by
    change q + pure (C q) - pure (C (q + pure (C q))) = q
    rw [map_add, hC, add_zero, add_sub_cancel_right]
  right_inv q := by
    change q - pure (C q) + pure (C (q - pure (C q))) = q
    rw [map_sub, hC, sub_zero, sub_add_cancel]
  map_add' q q' := by
    simp only [map_add]
    abel
  map_smul' t q := by simp only [map_smul, RingHom.id_apply, smul_add]

theorem outputShear_mk (hC : ∀ o, C (pure o) = 0) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    outputShear C hC (mk P D I c x n o) = mk P D I c x n (o + C (mk P D I c x n o)) := by
  change mk (S := S) P D I c x n o + mk 0 0 0 0 0 0 (C (mk P D I c x n o)) = _
  rw [mk_add]
  simp

end Param

private theorem scalarCopied_pure (i : Fin R) (o : S.output.α → ℂ) :
    (scalarStepMap E i + copiedRowJet E i) (Param.pure o) = outJet E i (Param.pure o) := by
  have hs : scalarStepMap E i (Param.pure o) = outJet E i (Param.pure o) :=
    scalarStepMap_eq_outJet E i rfl rfl rfl rfl rfl
  have hr : rowJets E i (Param.pure o) = 0 := by
    funext μ
    change E.inputChange i (Ambient.taylor (i.val + 1) E.endpoint
      (Extension.row (0 : Coeff h d R → ℂ) μ)) = 0
    simp [Extension.row, polynomial]
  simp only [LinearMap.add_apply, hs, copiedRowJet, LinearMap.comp_apply, hr, map_zero, add_zero]

variable (down : ∀ i j : Fin R, i < j → ∀ q : Param S h d R → ℂ, Param.P q = 0 →
  (scalarStepMap E j + copiedRowJet E j) q = 0 → (scalarStepMap E i + copiedRowJet E i) q = 0)

include down in
set_option maxHeartbeats 400000 in
private theorem exists_jetCorrection :
    ∃ C : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ), (∀ o, C (Param.pure o) = 0) ∧
      ∀ (i : Fin R) (q : Param S h d R → ℂ), Param.P q = 0 →
        ((scalarStepMap E i + copiedRowJet E i) q = 0 ↔
          E.outputStep ((i.val : ℤ) + 1) (Param.output q + C q)) := by
  have hR := A.order_pos
  let j : Fin R := ⟨R - 1, by omega⟩
  let L : (S.output.α → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
    outJet E j ∘ₗ Param.pure
  have hL : Function.Surjective L := exists_outJet E j
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  let C := s ∘ₗ ((scalarStepMap E j + copiedRowJet E j) - outJet E j)
  refine ⟨C, fun o => ?_, fun i q hq => ?_⟩
  · simp only [C, LinearMap.comp_apply, LinearMap.sub_apply, scalarCopied_pure, sub_self, map_zero]
  have hc : outJet E j (Param.pure (C q)) =
      (scalarStepMap E j + copiedRowJet E j) q - outJet E j q :=
    LinearMap.congr_fun hs ((scalarStepMap E j + copiedRowJet E j) q - outJet E j q)
  have ho : outJet E j (Param.pure (Param.output q)) = outJet E j q := rfl
  have hj : (scalarStepMap E j + copiedRowJet E j)
      (q - Param.pure (Param.output q + C q)) = 0 := by
    rw [map_sub, scalarCopied_pure, map_add, map_add, ho, hc,
      add_comm (outJet E j q), sub_add_cancel, sub_self]
  have hi : (scalarStepMap E i + copiedRowJet E i)
      (q - Param.pure (Param.output q + C q)) = 0 := by
    have hij : i ≤ j := by change i.val ≤ R - 1; omega
    rcases hij.eq_or_lt with h | h
    · subst i
      exact hj
    · exact down i j h (q - Param.pure (Param.output q + C q))
        (by rw [Param.P_sub, hq, Param.P_pure, sub_zero]) hj
  rw [map_sub, scalarCopied_pure, sub_eq_zero] at hi
  rw [hi, outJet_eq_zero_iff, Param.output_pure]

include down in
set_option maxHeartbeats 400000 in
/-- One linear output correction reads the active scalar condition as a
split condition at every level on which the moving lift is available. -/
theorem exists_scalarCorrection :
    ∃ C : (Param S h d R → ℂ) →ₗ[ℂ] (S.output.α → ℂ), (∀ o, C (Param.pure o) = 0) ∧
      ∀ k P D I c x n o, E.movingActive k P D →
        (E.scalarActive k P D I c x n o ↔
          E.scalarDormant k D I c x n (o + C (Param.mk 0 D I c x n o))) := by
  obtain ⟨C, hC, jets⟩ := exists_jetCorrection E down
  refine ⟨C, hC, fun k P D I c x n o hm => ?_⟩
  rcases le_or_gt k 0 with hk | hk
  · constructor
    · intro ha
      exact ⟨ha.1, fun h => absurd h (by omega), fun j hj => absurd hj (by omega)⟩
    · intro hd
      exact ⟨hd.1, fun i hi => absurd hi (by omega), fun h => absurd h (by omega)⟩
  rcases le_or_gt k (R : ℤ) with hR | hR
  · obtain ⟨i, rfl⟩ : ∃ i : Fin R, k = (i.val : ℤ) + 1 :=
      ⟨⟨(k - 1).toNat, by omega⟩, by dsimp; omega⟩
    rw [E.scalarActive_iff_copiedRowJet i P D I c x n o hm,
      jets i (Param.mk 0 D I c x n o) rfl, Param.output_mk]
    have hn : ¬(R : ℤ) < (i.val : ℤ) + 1 := by omega
    simp only [Extension.scalarDormant, E.movingActive_copyStep hm, hn, false_implies, true_and]
  · have hd := (hm.2 hR).2
    subst D
    constructor
    · intro ha
      obtain ⟨rfl, rfl, rfl, rfl, ho⟩ := ha.2.2 hR
      refine ⟨ha.1, fun _ => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
      change E.outputStep k (o + C (Param.pure o))
      rw [hC, add_zero]
      exact ho
    · rintro ⟨hc, hi, ho⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hi hR
      change E.outputStep k (o + C (Param.pure o)) at ho
      rw [hC, add_zero] at ho
      exact ⟨hc, fun i hij => absurd hij (by omega), fun _ => ⟨rfl, rfl, rfl, rfl, ho⟩⟩

include down in
/-- Pulling the dormant box back by this single automorphism gives the
active scalar reading on the zero-P chart, conditional on the moving lift. -/
theorem exists_scalarShear :
    ∃ T : (Param S h d R → ℂ) ≃ₗ[ℂ] (Param S h d R → ℂ),
      ∀ k P D I c x n o, E.movingActive k P D →
        (E.scalarActive k P D I c x n o ↔ T (Param.mk 0 D I c x n o) ∈ dormantBox E k) := by
  obtain ⟨C, hC, h⟩ := exists_scalarCorrection E down
  refine ⟨Param.outputShear C hC, fun k P D I c x n o hm => ?_⟩
  rw [Param.outputShear_mk, mem_dormantBox, Param.P_mk, Param.D_mk, Param.I_mk, Param.c_mk,
    Param.x_mk, Param.n_mk, Param.output_mk, E.dormant_iff, h k P D I c x n o hm]
  exact ⟨fun hd => ⟨⟨Submodule.zero_mem _, hd.1⟩, hd⟩, And.right⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
