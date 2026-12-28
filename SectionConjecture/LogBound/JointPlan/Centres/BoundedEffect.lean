import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses

/-!
# The ordinary scalar effect at the common centre

For P = 0 the only nonzero columns of the effect are the ordinary equation
jets, the constant, and the scaled point and time monomials. Their bounds
use the ordinary test and the conversion bound at the same embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {σ : Type} [Finite σ] {n : ℕ} {B K : ℝ}

private theorem norm_jointCoeff_pointColumn (z : Ambient.Space ℂ σ (n + 1)) :
    ‖jointCoeff σ n (JetArc.pointColumn z)‖ = ‖jetCoeff σ (n + 1) z‖ := by
  change ‖(jetCoeff σ (n + 1) z, (0 : Fin n → ℂ))‖ = _
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]

/-- All time coefficients, including the one stored in the point factor. -/
theorem norm_jointCoeff_timePower_le {θ : ℂ} (hB : 1 ≤ B) (ht : ‖θ‖ ≤ B) (k : ℕ) :
    ‖jointCoeff σ n (JetArc.timePower σ n θ k)‖ ≤ (2 * B) ^ k := by
  have hB₀ := zero_le_one.trans hB
  let f := TimeJet.project n ((PowerSeries.X + PowerSeries.C θ) ^ k)
  have hc (j : Fin (n + 1)) : ‖TimeJet.coeff n j f‖ ≤ (2 * B) ^ k := by
    dsimp only [f]
    rw [TimeJet.coeff_project, Outputs.coeff_X_add_C_pow, norm_mul, norm_pow,
      Complex.norm_natCast, mul_pow, mul_comm ((2 : ℝ) ^ k)]
    exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) ht _).trans
      (pow_le_pow_right₀ hB (Nat.sub_le _ _))) (by exact_mod_cast Nat.choose_le_two_pow k j.val)
        (Nat.cast_nonneg _) (by positivity)
  change ‖(jetCoeff σ (n + 1) (TimeJet.coeff n 0 f • 1),
    fun j : Fin n => TimeJet.coeff n j.succ f)‖ ≤ _
  rw [Prod.norm_def, map_smul, norm_smul]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) norm_jetCoeff_one_le).trans (hc 0))
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => hc j.succ)

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {b : Location A false} {E : Extension b}
    {Bd : Scales.Band} {k : ℝ}

/-- The marked Taylor matrix is read in the point factor, with zero time part. -/
theorem norm_jointCoeff_equation_le
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (b : Location A false) (i : Fin R) (j : S.equations.α) :
    ‖jointCoeff _ _ (b.equation i j)‖ ≤ Real.exp (k ^ (Bd.α + 10 * Bd.upper)) := by
  change ‖jointCoeff _ i.val (JetArc.pointColumn
    (Ambient.taylor (i.val + 1) A.jets.common (A.jets.equationColumn j)))‖ ≤ _
  rw [norm_jointCoeff_pointColumn]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun m => ?_
  have he := (hA.small i).entry j m
  rw [JetHeight.matrix, Matrix.of_apply, A.jets.equationColumn_map] at he
  rw [← JetHeight.proj_shift, jetCoeff_proj]
  exact he

/-- Both families of inputs have degrees below R. -/
def commonInputPrice (NX R : ℕ) (B K : ℝ) : ℝ :=
  B * ((((NX : ℝ) + 1) * (1 + K)) ^ (R - 1) + (2 * B) ^ (R - 1))

set_option maxHeartbeats 400000 in
theorem norm_jointCoeff_input_le (hconv : Conversion E B) (hK : 0 ≤ K)
    (hz : ∀ j, ‖A.jets.common j‖ ≤ K) (i : Fin R) (j : S.inputs.α) :
    ‖jointCoeff _ _ (b.input i j)‖ ≤ commonInputPrice (Fintype.card S.inputs.α) R B K := by
  have hB := hconv.one_le
  have hB₀ := zero_le_one.trans hB
  rw [Location.input, map_smul, norm_smul, commonInputPrice]
  refine mul_le_mul (hconv.input j).1 ?_ (norm_nonneg _) hB₀
  split
  · next m _ =>
    change ‖jointCoeff _ i.val (JetArc.pointColumn
      (Ambient.taylor (i.val + 1) A.jets.common (monomial m.val 1)))‖ ≤ _
    rw [norm_jointCoeff_pointColumn]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hL : (Fintype.card (Low A.jets.pointVariables.α (i.val + 1)) : ℝ) ≤
        Fintype.card S.inputs.α + 1 := by exact_mod_cast Outputs.card_low_le_inputs A i
    have hb : 1 ≤ ((Fintype.card S.inputs.α : ℝ) + 1) * (1 + K) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
        (le_add_of_nonneg_right hK)
    refine (norm_jetCoeff_taylor_monomial_le A.jets.common (β := 1 + K) (by positivity)
      (fun u => add_le_add_right (hz u) _) _ m.val rfl).trans ?_
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hL (by positivity)) _).trans
        (pow_le_pow_right₀ hb (Nat.le_sub_one_of_lt m.prop.2))
  · next q _ =>
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (norm_jointCoeff_timePower_le (σ := A.jets.pointVariables.α) (n := i.val)
      hB hconv.time.1 (q.val + 1)).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) hB) q.isLt)

/-- The noncopy effect before multiplication by the common ramp. -/
def commonEffectPrice (NI NX R : ℕ) (B K : ℝ) : ℝ :=
  NI * K + 1 + NX * commonInputPrice NX R B K

private theorem norm_sum_smul_le_card {ι V : Type} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {u : ι → ℂ} {v : ι → V}
    (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ K) :
    ‖∑ j, u j • v j‖ ≤ Fintype.card ι * K := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ι, K := Finset.sum_le_sum fun j _ => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu j)).trans (hv j)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option maxHeartbeats 400000 in
theorem norm_jointCoeff_effect_le
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (hconv : Conversion E B) (i : Fin R) (q : Param S h d R → ℂ)
    (hP : Param.P q = 0) (hq : ‖q‖ ≤ 1) :
    ‖jointCoeff _ _ (b.effectL i q)‖ ≤ commonEffectPrice (Fintype.card S.equations.α)
      (Fintype.card S.inputs.α) R B (Real.exp (k ^ (Bd.α + 10 * Bd.upper))) := by
  have hz : JetArc.pointColumn (n := i.val)
      (aeval (b.relative i).argument (polynomial (0 : Request h d → ℂ))) = 0 := by
    simp [polynomial, JetArc.pointColumn]
  rw [Location.effectL_apply, hP, Location.effect, hz, zero_add, commonEffectPrice]
  simp only [Outputs.negative_eq_zero, smul_zero, add_zero, map_add, map_sum, map_smul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact norm_sum_smul_le_card (u := Param.I q)
      (fun j => (norm_le_pi_norm q (.inr (.inr (.inl j)))).trans hq)
      (norm_jointCoeff_equation_le hA b i)
  · rw [JetArc.constantColumn, norm_jointCoeff_pointColumn, Algebra.algebraMap_eq_smul_one,
      map_smul, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_jetCoeff_one_le).trans
      ((norm_le_pi_norm q (.inr (.inr (.inr (.inl ()))))).trans hq)
  · exact norm_sum_smul_le_card (u := Param.x q)
      (fun j => (norm_le_pi_norm q (.inr (.inr (.inr (.inr (.inl j)))))).trans hq)
      (norm_jointCoeff_input_le hconv (Real.exp_pos _).le
        (fun j => MarkedPivots.norm_upper (hA.centre j)) i)

end
end SectionConjecture.LogBound.JointPlan.Centres
