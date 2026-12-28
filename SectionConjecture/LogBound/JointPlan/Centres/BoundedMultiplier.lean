import SectionConjecture.LogBound.JointPlan.Centres.MultipliedCopy

/-!
# Ordinary bounds on the copied multipliers

The Lie coordinates store 1 + Z at the common centre. The copied terms
in trrank 134–144 use powers of Z, with total degree at most d.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

section Product

variable {σ ι : Type} [Finite σ] {n : ℕ} {N K : ℝ}

/-- Charge each factor against the current product, including the initial ramp. -/
private theorem norm_jetCoeff_mul_pow_le
    (hN : (Fintype.card (Low σ n) : ℝ) ≤ N)
    (x y : Ambient.Space ℂ σ n) (hy : ‖jetCoeff σ n y‖ ≤ K) (k : ℕ) :
    ‖jetCoeff σ n (x * y ^ k)‖ ≤ ‖jetCoeff σ n x‖ * (N * K) ^ k := by
  have hN₀ := (Nat.cast_nonneg _).trans hN
  have hK := (norm_nonneg _).trans hy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    refine (norm_jetCoeff_mul_le _ _).trans ?_
    calc
      _ ≤ N * ((‖jetCoeff σ n x‖ * (N * K) ^ k) * K) :=
        mul_le_mul hN (mul_le_mul ih hy (norm_nonneg _) (by positivity))
          (by positivity) hN₀
      _ = _ := by rw [pow_succ]; ac_rfl

theorem norm_jetCoeff_mul_prod_pow_le
    (hN : (Fintype.card (Low σ n) : ℝ) ≤ N)
    (v : ι → Ambient.Space ℂ σ n) (hv : ∀ j, ‖jetCoeff σ n (v j)‖ ≤ K)
    (e : ι → ℕ) (s : Finset ι) (x : Ambient.Space ℂ σ n) :
    ‖jetCoeff σ n (x * ∏ j ∈ s, v j ^ e j)‖ ≤
      ‖jetCoeff σ n x‖ * (N * K) ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert j s hj ih =>
    have hN₀ := (Nat.cast_nonneg _).trans hN
    have hK := (norm_nonneg _).trans (hv j)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ← mul_assoc, pow_add, ← mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_right
      (norm_jetCoeff_mul_pow_le hN x _ (hv j) _) (by positivity))

end Product

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {b : Location A false} {E : Extension b} {B K : ℝ}

/-- After including the point jets, a Lie coordinate is still a single
ordinary coordinate minus one. -/
theorem norm_jetCoeff_pointMap_lie_le (b : Location A false) (i : Fin R) (l : Fin h) :
    ‖jetCoeff _ _ (A.pointMap i ((b.relative i).lie l))‖ ≤
      2 + ‖A.jets.common (A.jets.torusAndLie (.inr l))‖ := by
  let j := A.jets.torusAndLie (.inr l)
  let z : A.outputVariables.α → ℂ := fun _ => A.jets.common j
  have hd : A.pointMap i (Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1) j) =
      Ambient.delta ℂ A.outputVariables.α (i.val + 1) (A.outputCoordinates (.inl j)) :=
    aeval_X (fun k => Ambient.delta ℂ A.outputVariables.α (i.val + 1)
      (A.outputCoordinates (.inl k))) j
  have hc : A.pointMap i (Ambient.coord (i.val + 1) A.jets.common j) =
      Ambient.coord (i.val + 1) z (A.outputCoordinates (.inl j)) := by
    simp only [Ambient.coord, map_add, hd, AlgHom.commutes, z]
  change ‖jetCoeff _ _ (A.pointMap i (Ambient.coord (i.val + 1) A.jets.common j - 1))‖ ≤
    2 + ‖A.jets.common j‖
  rw [map_sub, map_one, hc, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_jetCoeff_coord_le z _) norm_jetCoeff_one_le).trans ?_)
  change 1 + ‖A.jets.common j‖ + 1 ≤ 2 + ‖A.jets.common j‖
  exact le_of_eq (by ring)

/-- Uniform price for all orders and all requests, with N output slots
and ordinary coordinates bounded by K. -/
def copiedMultiplierPrice (N d : ℕ) (B K : ℝ) : ℝ :=
  B * (((N : ℝ) + 1) * (2 + K)) ^ d

set_option maxHeartbeats 400000 in
theorem jetBound_copiedMultiplier (hconv : Conversion E B) (i : Fin R) (hK : 0 ≤ K)
    (hz : ∀ l, ‖A.jets.common (A.jets.torusAndLie (.inr l))‖ ≤ K) (μ : Request h d) :
    JetBound (copiedMultiplierPrice (Fintype.card S.output.α) d B K)
      (copiedMultiplier E i μ) := by
  let N : ℝ := Fintype.card S.output.α
  have hN : (Fintype.card (Low A.outputVariables.α (i.val + 1)) : ℝ) ≤ N := by
    exact Nat.cast_le.mpr (Outputs.card_low_le_output A i)
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hbase : 1 ≤ (N + 1) * (2 + K) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hN₀) (by linarith)
  have hB := zero_le_one.trans hconv.one_le
  let v := fun l : Fin h => A.pointMap i ((b.relative i).lie l)
  have hv (l : Fin h) : ‖jetCoeff _ _ (v l)‖ ≤ 2 + K :=
    (norm_jetCoeff_pointMap_lie_le b i l).trans (add_le_add_right (hz l) _)
  apply jetBound_of_norm_le
  simp only [copiedMultiplier, map_prod, map_pow]
  refine (norm_jetCoeff_mul_prod_pow_le (hN.trans (le_add_of_nonneg_right zero_le_one))
    v hv μ.exp Finset.univ (E.ramp i).val).trans ?_
  exact mul_le_mul (norm_jetCoeff_le_of_jetBound hB (hconv.ramp i).1)
    (pow_le_pow_right₀ hbase μ.degree_le) (by positivity) hB

/-- The ordinary minor test at the chosen embedding supplies the only
centre bound used by the copied multipliers. -/
theorem jetBound_copiedMultiplier_of_ordinaryAt {Bd : Scales.Band} {k : ℝ}
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (i : Fin R) (μ : Request h d) :
    JetBound (copiedMultiplierPrice (Fintype.card S.output.α) d B
      (Real.exp (k ^ (Bd.α + 10 * Bd.upper)))) (copiedMultiplier E i μ) :=
  jetBound_copiedMultiplier hconv i (Real.exp_pos _).le
    (fun l => MarkedPivots.norm_upper (hA.centre (A.jets.torusAndLie (.inr l)))) μ

end
end SectionConjecture.LogBound.JointPlan.Centres
