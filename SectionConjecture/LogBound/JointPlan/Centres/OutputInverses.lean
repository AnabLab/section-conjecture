import SectionConjecture.LogBound.JointPlan.Centres.Minors
import SectionConjecture.LogBound.JointPlan.Centres.UniformOutputs

/-!
# Bounded right inverses of the rescaled effects of the restrictions

Lemma 17.1, the upper rows `I`, `P_c`, `C` and `CX` (trrank 200–207). At every active step,
`Extension.outputSections'` takes a right inverse of the rescaled effect `weff₀ ∘ keep` of the
restriction on its range, bounded by the conversion bound. This file supplies it for the four
restrictions on which it is used.

* `.constant` (`P_c`) and `.scalar` with `C` only: the range is the line of the constant column,
  and reading the constant coefficient gives a right inverse with bound one. Every conversion
  bound is at least one (`Conversion.one_le`).
* `.zero` with `I`: the effect is the combination of the Taylor images of the equation columns,
  whose coefficients are given by the transposed ordinary Taylor matrix. Its right inverse at a
  retained embedding (`OrdinaryAt.inverse`) is a right inverse of the effect, with a bound that
  depends on the Hodge data only through the scale.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- A conversion bound is at least one, since it bounds the time centre and its inverse. -/
theorem Conversion.one_le {A : HodgeData S H} {b : Location A false} {E : Extension b} {B : ℝ}
    (hconv : Conversion E B) : 1 ≤ B := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans hconv.time.1
  have h1 : ‖b.theta‖ * ‖b.theta⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ b.theta_ne, norm_one]
  have h2 := mul_le_mul hconv.time.1 hconv.time.2 (norm_nonneg _) h0
  nlinarith

namespace Outputs

/-! ### The constant coefficient -/

/-- The constant coefficient of the point part of a joint jet. -/
def constCoeff (σ : Type) [Finite σ] (n : ℕ) : Ambient.Joint σ n →ₗ[ℂ] ℂ :=
  LinearMap.proj (⟨0, by simp⟩ : Low σ (n + 1)) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ jointCoeff σ n

/-- The constant coefficient of the constant column `t` is `t`. -/
theorem constCoeff_constantColumn (σ : Type) [Finite σ] (n : ℕ) (t : ℂ) :
    constCoeff σ n (JetArc.constantColumn σ n t) = t := by
  change jetCoeff σ (n + 1) (algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) t) ⟨0, by simp⟩ = t
  rw [← (Ambient.proj ℂ σ (n + 1)).commutes t, jetCoeff_proj]
  simp

/-- The constant coefficient is bounded by the coefficients of the joint jet. -/
theorem norm_constCoeff_le {σ : Type} [Finite σ] {n : ℕ} (y : Ambient.Joint σ n) :
    ‖constCoeff σ n y‖ ≤ ‖jointCoeff σ n y‖ :=
  (norm_le_pi_norm (jointCoeff σ n y).1 _).trans (norm_fst_le _)

/-! ### The rescaled effect of a restriction -/

/-- The rescaled effect of a restriction, block by block. -/
theorem weff₀_keep_eq (A : HodgeData S H) (i : Fin R) (mode : Preliminary)
    (keepI keepC keepX : Bool) (q : Param S h d R → ℂ) :
    weff₀ A i (keep mode keepI keepC keepX q) =
      (keepP mode * Param.P q (DigitBlocks.origin h d) + flag keepC * Param.c q) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
      ∑ j, (keepE mode keepI * Param.I q j) •
        JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
      ∑ j, (flag keepX * Param.x q j) • col₀ A i j := by
  change (Param.P (keep mode keepI keepC keepX q) (DigitBlocks.origin h d) +
      Param.c (keep mode keepI keepC keepX q)) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I (keep mode keepI keepC keepX q) j •
      JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
    ∑ j, Param.x (keep mode keepI keepC keepX q) j • col₀ A i j = _
  rw [P_keep, I_keep, c_keep, x_keep, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  rfl

/-- A restriction whose rescaled effect is a multiple of the constant column has a right
inverse with bound one: read the constant coefficient. -/
theorem exists_inverse_of_constantColumn (A : HodgeData S H) (i : Fin R) {mode : Preliminary}
    {keepI keepC keepX : Bool}
    (hW : ∀ q, ∃ s : ℂ, weff₀ A i (keep mode keepI keepC keepX q) =
      s • JetArc.constantColumn A.jets.pointVariables.α i.val 1)
    (u : Param S h d R → ℂ) (hu : weff₀ A i (keep mode keepI keepC keepX u) =
      JetArc.constantColumn A.jets.pointVariables.α i.val 1) (hu1 : ‖u‖ ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  refine ⟨(constCoeff _ _).smulRight u, ?_, fun y => ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨s, hs⟩ := hW q
    rw [LinearMap.comp_apply, hs, LinearMap.smulRight_apply, map_smul, map_smul, map_smul, hu,
      constCoeff_constantColumn, smul_eq_mul, mul_one]
  · rw [LinearMap.smulRight_apply, norm_smul]
    calc ‖constCoeff _ _ y‖ * ‖u‖ ≤ ‖jointCoeff A.jets.pointVariables.α i.val y‖ * 1 :=
          mul_le_mul (norm_constCoeff_le y) hu1 (norm_nonneg _) (norm_nonneg _)
      _ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
          rw [mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) hB

/-- The restriction `P_c` (`.constant`, nothing else kept): its rescaled effect is the constant
column times `P(0)`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_constant (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .constant false false false),
        weff₀ A i (keep .constant false false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.P q (DigitBlocks.origin h d), ?_⟩)
    (Pi.single (.inl (DigitBlocks.origin h d)) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.P]

/-- The restriction `C` (`.scalar`, only the extra constant kept): its rescaled effect is the
constant column times `c`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_c (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .scalar false true false),
        weff₀ A i (keep .scalar false true false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.c q, ?_⟩)
    (Pi.single (.inr (.inr (.inr (.inl ())))) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.c]

/-! ### Monotonicity in the bound -/

/-- A right inverse of the rescaled effect with bound `K` has every bound `B ≥ K`. -/
theorem exists_inverse_mono {A : HodgeData S H} {i : Fin R} {mode : Preliminary}
    {keepI keepC keepX : Bool} {K B : ℝ} (hKB : K ≤ B)
    (hG : ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ K * ‖jointCoeff A.jets.pointVariables.α i.val y‖) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  obtain ⟨G, hG1, hG2⟩ := hG
  exact ⟨G, hG1, fun y => (hG2 y).trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))⟩

/-- The point jets of order at most `i` are the constant and nonconstant monomials of degree
below `R`, which are scalar inputs. -/
theorem card_low_le_inputs (A : HodgeData S H) (i : Fin R) :
    Fintype.card (Low A.jets.pointVariables.α (i.val + 1)) ≤ Fintype.card S.inputs.α + 1 := by
  classical
  rw [← Fintype.card_option]
  refine Fintype.card_le_of_injective (fun m => if hm : m.val = 0 then none else
    some (A.jets.inputColumns.symm (.inl ⟨m.val,
      Nat.pos_of_ne_zero fun h0 => hm ((Finsupp.degree_eq_zero_iff _).mp h0),
      by have := m.prop; have := i.isLt; omega⟩))) ?_
  intro m m' hmm
  by_cases hm : m.val = 0 <;> by_cases hm' : m'.val = 0
  · exact Subtype.ext (hm.trans hm'.symm)
  · simp [hm, hm'] at hmm
  · simp [hm, hm'] at hmm
  · simp only [hm, hm', dite_false, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.mk.injEq] at hmm
    exact Subtype.ext hmm

/-! ### The equation columns -/

/-- Point columns add up to the point column of the sum. -/
theorem sum_smul_pointColumn {σ : Type} {n : ℕ} {ι : Type} [Fintype ι] (a : ι → ℂ)
    (x : ι → Ambient.Space ℂ σ (n + 1)) :
    ∑ j, a j • JetArc.pointColumn (x j) = JetArc.pointColumn (n := n) (∑ j, a j • x j) := by
  refine Prod.ext ?_ ?_
  · simp [JetArc.pointColumn, Prod.fst_sum]
  · simp [JetArc.pointColumn, Prod.snd_sum]

/-- The rescaled effect of the restriction `I`: the Taylor images of the equation columns. -/
theorem weff₀_keep_zero (A : HodgeData S H) (i : Fin R) (q : Param S h d R → ℂ) :
    weff₀ A i (keep .zero true false false q) = JetArc.pointColumn (∑ j, Param.I q j •
      Ambient.taylor (i.val + 1) A.jets.common (A.jets.equationColumn j)) := by
  rw [weff₀_keep_eq, ← sum_smul_pointColumn]
  simp [keepP, keepE, flag, JetArc.polynomialColumn]

/-- The transposed ordinary Taylor matrix sends equation inputs to the coefficients of the
combination of the Taylor images of the equation columns. -/
theorem matrix_transpose_mulVecLin (A : HodgeData S H) (i : Fin R) (v : S.equations.α → ℂ) :
    (JetHeight.matrix (i.val + 1) A.jets.embedding A.jets.common
      A.jets.ordinaryEquationColumn).transpose.mulVecLin v =
      jetCoeff _ (i.val + 1) (∑ j, v j •
        Ambient.taylor (i.val + 1) A.jets.common (A.jets.equationColumn j)) := by
  funext m
  rw [Matrix.mulVecLin_apply, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.transpose_apply, JetHeight.matrix,
    Matrix.of_apply, ← JetHeight.proj_shift, jetCoeff_proj, A.jets.equationColumn_map]

/-- Parameters with only equation inputs are bounded by the equation inputs. -/
theorem norm_mk_I_le (v : S.equations.α → ℂ) :
    ‖(Param.mk 0 0 v 0 0 0 0 : Param S h d R → ℂ)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => ?_
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact norm_le_pi_norm v j
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)

/-- The restriction `I` (`.zero`, only the equation inputs kept). A right inverse of the
transposed ordinary Taylor matrix at the order of the step gives a right inverse of the rescaled
effect with the same bound. -/
theorem exists_inverse_zero (A : HodgeData S H) (i : Fin R) {K : ℝ}
    (hK : MarkedPivots.RightInverse (JetHeight.matrix (i.val + 1) A.jets.embedding
      A.jets.common A.jets.ordinaryEquationColumn) K) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .zero true false false),
        weff₀ A i (keep .zero true false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ K * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  obtain ⟨L, hL, hLb⟩ := hK
  have hK0 : 0 ≤ K := by
    have : Nonempty (JetHeight.Column A.jets.pointVariables.α (i.val + 1)) := ⟨⟨0, by simp⟩⟩
    have h1 := hLb fun _ => 1
    rw [pi_norm_const, norm_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  let G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ) :=
    { toFun := fun y => Param.mk 0 0 (L (jetCoeff _ _ y.1)) 0 0 0 0
      map_add' := fun y y' => by
        rw [Param.mk_add]
        simp only [Prod.fst_add, map_add, add_zero]
      map_smul' := fun t y => by
        rw [RingHom.id_apply, Param.mk_smul]
        simp only [Prod.smul_fst, map_smul, smul_zero, mul_zero] }
  refine ⟨G, ?_, fun y => ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [LinearMap.comp_apply, weff₀_keep_zero A i q]
    change weff₀ A i (keep .zero true false false (Param.mk 0 0 (L (jetCoeff _ _
      (∑ j, Param.I q j • Ambient.taylor (i.val + 1) A.jets.common
        (A.jets.equationColumn j)))) 0 0 0 0)) = _
    rw [weff₀_keep_zero, Param.I_mk]
    congr 1
    apply jetCoeff_injective
    rw [← matrix_transpose_mulVecLin, ← matrix_transpose_mulVecLin]
    exact hL _ ⟨Param.I q, rfl⟩
  · change ‖(Param.mk 0 0 (L (jetCoeff _ _ y.1)) 0 0 0 0 : Param S h d R → ℂ)‖ ≤ _
    refine (norm_mk_I_le _).trans ((hLb _).trans (mul_le_mul_of_nonneg_left ?_ hK0))
    exact norm_fst_le (jointCoeff A.jets.pointVariables.α i.val y)

/-- The restriction `I` at a retained embedding (`PairAt.ordinary`): `OrdinaryAt.inverse` gives
the right inverse, with the Cramer bound of the ordinary minors. The bound depends on the Hodge
data only through the scale. -/
theorem exists_inverse_zero_of_ordinaryAt (A : HodgeData S H) {Bd : Scales.Band} {k : ℝ}
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (i : Fin R) {B : ℝ}
    (hB : (Fintype.card S.inputs.α + 1 : ℝ) * (Fintype.card S.equations.α : ℝ) ^ 2 *
      Real.exp (2 * k ^ (Bd.α + 10 * Bd.upper)) ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .zero true false false),
        weff₀ A i (keep .zero true false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  refine exists_inverse_mono (le_trans ?_ hB) (exists_inverse_zero A i (hA.inverse i))
  have hc : (Nat.card (JetHeight.Column A.jets.pointVariables.α (i.val + 1)) : ℝ) ≤
      Fintype.card S.inputs.α + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_low_le_inputs A i
  rw [Nat.card_eq_fintype_card (α := S.equations.α)]
  gcongr

end Outputs

end
end SectionConjecture.LogBound.JointPlan.Centres
