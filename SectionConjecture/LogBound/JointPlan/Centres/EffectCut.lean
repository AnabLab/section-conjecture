import SectionConjecture.LogBound.JointPlan.Centres.ScalarCuts

/-!
# Restricting the scalar effect to a smaller jet

The point coordinates are projected in the displacement algebra. In time
only the positive coefficients through the smaller order survive. Arc
substitution is compatible with both operations because all the orders
read coefficients of the same formal series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Equations.Jet.Ambient

variable {σ : Type} {m n : ℕ}

/-- Restrict a joint point and time jet, keeping the constant in the point part. -/
def cutJoint (h : m ≤ n) : Joint σ n →ₗ[ℂ] Joint σ m where
  toFun x := (cut (Nat.succ_le_succ h) x.1, fun k => x.2 (Fin.castLE h k))
  map_add' x y := Prod.ext ((cut (Nat.succ_le_succ h)).map_add x.1 y.1) rfl
  map_smul' c x := Prod.ext (map_smul (cut (k := ℂ) (σ := σ) (Nat.succ_le_succ h)) c x.1) rfl

theorem cutJoint_fst (h : m ≤ n) (x : Joint σ n) :
    (cutJoint h x).1 = cut (Nat.succ_le_succ h) x.1 := rfl

theorem cutJoint_snd (h : m ≤ n) (x : Joint σ n) (k : Fin m) :
    (cutJoint h x).2 k = x.2 (Fin.castLE h k) := rfl

end SectionConjecture.LogBound.Equations.Jet.Ambient

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

section Columns

variable {σ : Type} {m n : ℕ}

theorem JetArc.cut_pointColumn (h : m ≤ n) (x : Ambient.Space ℂ σ (n + 1)) :
    Ambient.cutJoint h (JetArc.pointColumn x) =
      JetArc.pointColumn (Ambient.cut (Nat.succ_le_succ h) x) := rfl

theorem JetArc.cut_polynomialColumn (h : m ≤ n) (c : σ → ℂ) (p : MvPolynomial σ ℂ) :
    Ambient.cutJoint h (JetArc.polynomialColumn c p) = JetArc.polynomialColumn c p := by
  simp only [JetArc.polynomialColumn, JetArc.cut_pointColumn, Ambient.cut_taylor]

set_option maxHeartbeats 400000 in
/-- The positive time coordinates are read at the same indices in the original series. -/
theorem TimeJet.cut_inJoint (h : m ≤ n) (f : PowerSeries ℂ) :
    Ambient.cutJoint h (TimeJet.inJoint σ n (TimeJet.project n f)) =
      TimeJet.inJoint σ m (TimeJet.project m f) := by
  apply Prod.ext
  · rw [Ambient.cutJoint_fst]
    change Ambient.cut (Nat.succ_le_succ h)
      (TimeJet.coeff n 0 (TimeJet.project n f) • (1 : Ambient.Space ℂ σ (n + 1))) =
        TimeJet.coeff m 0 (TimeJet.project m f) • (1 : Ambient.Space ℂ σ (m + 1))
    rw [TimeJet.coeff_project, TimeJet.coeff_project, map_smul, map_one] <;> rfl
  · funext k
    rw [Ambient.cutJoint_snd]
    change TimeJet.coeff n (Fin.castLE h k).succ (TimeJet.project n f) =
      TimeJet.coeff m k.succ (TimeJet.project m f)
    rw [TimeJet.coeff_project, TimeJet.coeff_project] <;> rfl

theorem JetArc.cut_timePower (h : m ≤ n) (θ : ℂ) (q : ℕ) :
    Ambient.cutJoint h (JetArc.timePower σ n θ q) = JetArc.timePower σ m θ q :=
  TimeJet.cut_inJoint h _

end Columns

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {i j : Fin R}

/-- Higher powers of the separate time displacement die in the smaller
output algebra. All lower powers retain their coefficient. -/
theorem HodgeData.cut_includeJet (A : HodgeData S H) (hij : i.val ≤ j.val)
    (x : Ambient.Joint A.jets.pointVariables.α j.val) :
    Ambient.cut (Nat.succ_le_succ hij) (A.includeJet j x) =
      A.includeJet i (Ambient.cutJoint hij x) := by
  simp only [HodgeData.includeJet, map_add, A.cut_pointMap hij, map_sum, map_smul, map_pow,
    Ambient.cut_delta, Ambient.cutJoint_fst, Ambient.cutJoint_snd]
  refine congrArg (A.pointMap i (Ambient.cut (Nat.succ_le_succ hij) x.1) + ·) ?_
  symm
  refine Fintype.sum_of_injective (Fin.castLE hij) (Fin.castLE_injective hij) _ _ ?_
    (fun _ => rfl)
  intro k hk
  have hle : i.val ≤ k.val := le_of_not_gt fun hlt => hk ⟨⟨k.val, hlt⟩, Fin.ext rfl⟩
  rw [pow_eq_zero_of_le (Nat.succ_le_succ hle)
    (Coding.JetUnit.nil (d := i.val + 1) (A.outputCoordinates (.inr ()))), smul_zero]

/-- The point constant and every retained positive coefficient agree
for arc substitution at the two orders. -/
theorem JetData.cut_timeCorrection (a : JetData S H) (hij : i.val ≤ j.val)
    (x : Ambient.Joint a.pointVariables.α j.val) :
    Ambient.cutJoint hij ((a.arc j).timeCorrection x) =
      (a.arc i).timeCorrection (Ambient.cutJoint hij x) := by
  obtain ⟨x, w⟩ := x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ
    ((idealOfVars a.pointVariables.α ℂ) ^ (j.val + 1)) x
  apply Prod.ext
  · change Ambient.cut (Nat.succ_le_succ hij)
      (aeval (0 : a.pointVariables.α → ℂ) p •
        (1 : Ambient.Space ℂ a.pointVariables.α (j.val + 1))) =
      aeval (0 : a.pointVariables.α → ℂ) p •
        (1 : Ambient.Space ℂ a.pointVariables.α (i.val + 1))
    rw [map_smul, map_one]
  · funext k
    change (a.arc j).arc.positive (Ambient.proj ℂ _ (j.val + 1) p) (Fin.castLE hij k) +
        w (Fin.castLE hij k) =
      (a.arc i).arc.positive (Ambient.proj ℂ _ (i.val + 1) p) k + w (Fin.castLE hij k)
    rw [a.arc_taylor, a.arc_taylor] <;> rfl

namespace Location

variable (b : Location A arc) (hij : i.val ≤ j.val)

theorem cut_equation (l : S.equations.α) :
    Ambient.cutJoint hij (b.equation j l) = b.equation i l := by
  cases arc <;>
    simp [equation, JetArc.graphColumn, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, A.jets.cut_timeCorrection hij, JetArc.cut_polynomialColumn]

theorem cut_input (l : S.inputs.α) :
    Ambient.cutJoint hij (b.input j l) = b.input i l := by
  unfold input
  rw [map_smul]
  cases A.jets.inputColumns l <;>
    simp only [JetArc.cut_polynomialColumn, JetArc.cut_timePower]

theorem cut_negative (l : S.inputs.α) :
    Ambient.cutJoint hij (b.negative j l) = b.negative i l := by
  cases arc <;>
    simp [negative, A.jets.cut_timeCorrection hij, b.cut_input hij]

variable (I : S.equations.α → ℂ) (c : ℂ) (X N : S.inputs.α → ℂ)

/-- With the relative polynomial set to zero there is no logarithm
compatibility assumption on the location. -/
theorem cut_effect_zero :
    Ambient.cutJoint hij (b.effect j 0 I c X N) = b.effect i 0 I c X N := by
  have hzero : polynomial (0 : Request h d → ℂ) = 0 := by simp [polynomial]
  simp only [effect, hzero, map_zero, map_add, map_sum, map_smul, JetArc.constantColumn,
    JetArc.cut_pointColumn, AlgHom.commutes, b.cut_equation hij, b.cut_input hij,
    b.cut_negative hij]

/-- The entire scalar effect of the equation, constant and input columns
commutes with projection in the output jet algebra. -/
theorem cut_includeJet_effect_zero :
    Ambient.cut (Nat.succ_le_succ hij) (A.includeJet j (b.effect j 0 I c X N)) =
      A.includeJet i (b.effect i 0 I c X N) := by
  rw [A.cut_includeJet hij, b.cut_effect_zero hij]

end Location
end SectionConjecture.LogBound.JointPlan.Centres
