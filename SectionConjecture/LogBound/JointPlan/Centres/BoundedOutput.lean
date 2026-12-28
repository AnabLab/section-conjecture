import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses
import SectionConjecture.LogBound.JointPlan.Centres.RowLevels

/-!
# A bounded section of the output jet

Undo the output change, retain the low monomials of the displacement jet,
then translate back to the original output coordinates. The section uses
no coefficients at higher centred degrees.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

namespace Outputs

variable (A : HodgeData S H) (z : A.outputVariables.α → ℂ)

/-- Output coordinates for a monomial in the displacements from z. -/
def shiftedColumn (m : A.outputVariables.α →₀ ℕ) (j : S.output.α) : ℂ :=
  (JetHeight.shift (-z) (monomial m (1 : ℂ))).coeff (A.outputColumns j).val

theorem out_shiftedColumn {m : A.outputVariables.α →₀ ℕ} (hm : m.degree < 2 * R - 1) :
    Extension.out A (shiftedColumn A z m) = JetHeight.shift (-z) (monomial m (1 : ℂ)) := by
  let p := JetHeight.shift (-z) (monomial m (1 : ℂ))
  have hp : p.totalDegree < 2 * R - 1 := (totalDegree_shift_monomial_le _ _).trans_lt hm
  calc
    Extension.out A (shiftedColumn A z m) =
        ∑ q : Low A.outputVariables.α (2 * R - 1), p.coeff q.val • monomial q.val (1 : ℂ) := by
      unfold Extension.out
      apply Fintype.sum_equiv A.outputColumns
      intro j
      simp only [shiftedColumn, p, smul_monomial, smul_eq_mul, mul_one]
    _ = _ := sum_low_coeff_smul_monomial p hp

theorem card_low_le_output (i : Fin R) :
    Fintype.card (Low A.outputVariables.α (i.val + 1)) ≤ Fintype.card S.output.α := by
  let e : Low A.outputVariables.α (i.val + 1) → Low A.outputVariables.α (2 * R - 1) :=
    fun m => ⟨m.val, by have := m.prop; omega⟩
  have he : Function.Injective e := by
    intro m n hmn
    exact Subtype.ext (congrArg (fun z : Low A.outputVariables.α (2 * R - 1) => z.val) hmn)
  exact Fintype.card_le_of_injective _ (A.outputColumns.symm.injective.comp he)

set_option maxHeartbeats 400000 in
theorem norm_shiftedColumn_le {B : ℝ} (hB : 1 ≤ B) (hz : ∀ j, ‖z j‖ ≤ B)
    (i : Fin R) (m : Low A.outputVariables.α (i.val + 1)) :
    ‖shiftedColumn A z m.val‖ ≤ (Fintype.card S.output.α * (1 + B)) ^ (R - 1) := by
  have hB0 := zero_le_one.trans hB
  have hd := m.prop
  let u : Low A.outputVariables.α (2 * R - 1) := ⟨m.val, by omega⟩
  have hc : Fintype.card (Low A.outputVariables.α (2 * R - 1)) = Fintype.card S.output.α :=
    (Fintype.card_congr A.outputColumns).symm
  have hN : 1 ≤ (Fintype.card S.output.α : ℝ) := by
    have : 0 < Fintype.card S.output.α := Fintype.card_pos_iff.mpr ⟨A.outputColumns.symm u⟩
    exact_mod_cast this
  have hbase : 1 ≤ Fintype.card S.output.α * (1 + B) :=
    one_le_mul_of_one_le_of_one_le hN (le_add_of_nonneg_right hB0)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hn := norm_coeff_shift_neg_le z (β := 1 + B) (by positivity)
    (fun l => add_le_add le_rfl (hz l)) u (A.outputColumns j)
  rw [hc] at hn
  have hu : u.val.degree ≤ R - 1 := by
    change m.val.degree ≤ R - 1
    omega
  exact hn.trans (pow_le_pow_right₀ hbase hu)

end Outputs

variable {A : HodgeData S H}

section Section

variable {arc : Bool} {b : Location A arc} (E : Extension b) (i : Fin R)

/-- The low-degree section in ordinary output coordinates. -/
def outJetSection :
    Ambient.Space ℂ A.outputVariables.α (i.val + 1) →ₗ[ℂ] (S.output.α → ℂ) :=
  Fintype.linearCombination ℂ (fun m : Low A.outputVariables.α (i.val + 1) =>
    Outputs.shiftedColumn A E.output m.val) ∘ₗ
      jetCoeff _ _ ∘ₗ (E.outputChange i).symm.toLinearMap

variable (y : Ambient.Space ℂ A.outputVariables.α (i.val + 1))

theorem outJetSection_apply :
    outJetSection E i y = ∑ m : Low A.outputVariables.α (i.val + 1),
      jetCoeff _ _ ((E.outputChange i).symm y) m • Outputs.shiftedColumn A E.output m.val := by
  simp only [outJetSection, LinearMap.comp_apply, Fintype.linearCombination_apply,
    AlgEquiv.toLinearMap_apply]

theorem outJetSection_shift :
    JetHeight.shift E.output (Extension.out A (outJetSection E i y)) =
      ∑ m : Low A.outputVariables.α (i.val + 1),
        jetCoeff _ _ ((E.outputChange i).symm y) m • monomial m.val (1 : ℂ) := by
  let F := (JetHeight.shift E.output).toLinearMap ∘ₗ Outputs.outL A
  change F (outJetSection E i y) = _
  rw [outJetSection_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : m.val.degree < 2 * R - 1 := by have := m.prop; omega
  have he : F (Outputs.shiftedColumn A E.output m.val) = monomial m.val 1 := by
    change JetHeight.shift E.output (Extension.out A (Outputs.shiftedColumn A E.output m.val)) = _
    rw [Outputs.out_shiftedColumn A E.output hm, Outputs.shift_shift_neg]
  rw [map_smul, he]

/-- Recover the prescribed jet after translating and changing coordinates. -/
theorem outJet_outJetSection :
    outJet E i (Param.pure (outJetSection E i y)) = y := by
  change E.outputChange i
    (Ambient.taylor (i.val + 1) E.output (Extension.out A (outJetSection E i y))) = y
  rw [← JetHeight.proj_shift, outJetSection_shift, map_sum]
  simp only [map_smul]
  rw [Outputs.sum_jetCoeff_smul_proj, AlgEquiv.apply_symm_apply]

theorem outJetSection_rightInverse :
    (outJet E i ∘ₗ Param.pure) ∘ₗ outJetSection E i = LinearMap.id :=
  LinearMap.ext (outJet_outJetSection E i)

/-- In particular no unspecified higher-degree terms have been chosen. -/
theorem centredOut_outJetSection_high (j : S.output.α)
    (hj : i.val + 1 ≤ (A.outputColumns j).val.degree) :
    centredOut A E.output (outJetSection E i y) j = 0 := by
  classical
  change MvPolynomial.coeff (A.outputColumns j).val
    (JetHeight.shift E.output (Extension.out A (outJetSection E i y))) = 0
  rw [outJetSection_shift, coeff_sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hne : m.val ≠ (A.outputColumns j).val := by
    intro he
    have hm := m.prop
    rw [he] at hm
    exact (not_lt_of_ge hj) hm
  rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_right hne, smul_zero]

end Section

/-- Uniform over all jet orders and all extensions with the same conversion bound. -/
def outJetSectionPrice (N R : ℕ) (B : ℝ) : ℝ :=
  N * ((N : ℝ) * (1 + B)) ^ (R - 1) * B

variable {b : Location A false} {E : Extension b} {B : ℝ}

set_option maxHeartbeats 400000 in
theorem norm_outJetSection_le (hconv : Conversion E B) (i : Fin R)
    (y : Ambient.Space ℂ A.outputVariables.α (i.val + 1)) :
    ‖outJetSection E i y‖ ≤ outJetSectionPrice (Fintype.card S.output.α) R B *
      ‖jetCoeff _ _ y‖ := by
  have hB := zero_le_one.trans hconv.one_le
  have hL : (Fintype.card (Low A.outputVariables.α (i.val + 1)) : ℝ) ≤
      Fintype.card S.output.α := by exact_mod_cast Outputs.card_low_le_output A i
  have he : ‖jetCoeff _ _ ((E.outputChange i).symm y)‖ ≤ B * ‖jetCoeff _ _ y‖ :=
    norm_jetCoeff_map_le hB (E.outputChange i).symm.toLinearMap
      (fun x hx => (hconv.change i x hx).2) y
  let K := (Fintype.card S.output.α * (1 + B)) ^ (R - 1)
  rw [outJetSection_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m : Low A.outputVariables.α (i.val + 1), (B * ‖jetCoeff _ _ y‖) * K := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_smul]
      exact mul_le_mul ((norm_le_pi_norm _ m).trans he)
        (Outputs.norm_shiftedColumn_le A E.output hconv.one_le hconv.output i m)
        (norm_nonneg _) (by positivity)
    _ ≤ Fintype.card S.output.α * ((B * ‖jetCoeff _ _ y‖) * K) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hL (by unfold K; positivity)
    _ = _ := by unfold K outJetSectionPrice; ac_rfl

theorem outJetSection_entry_le (hconv : Conversion E B) (i : Fin R)
    {y : Ambient.Space ℂ A.outputVariables.α (i.val + 1)} {D : ℝ}
    (hD : 0 ≤ D) (hy : JetBound D y) (j : S.output.α) :
    ‖outJetSection E i y j‖ ≤ outJetSectionPrice (Fintype.card S.output.α) R B * D := by
  have hB := zero_le_one.trans hconv.one_le
  exact (norm_le_pi_norm _ j).trans ((norm_outJetSection_le hconv i y).trans
    (mul_le_mul_of_nonneg_left (norm_jetCoeff_le_of_jetBound hD hy)
      (by unfold outJetSectionPrice; positivity)))

open Classical in
/-- Entry bound for the section matrix in the displacement monomial basis. -/
theorem outJetSection_basis_le (hconv : Conversion E B) (i : Fin R)
    (m : Low A.outputVariables.α (i.val + 1)) (j : S.output.α) :
    ‖outJetSection E i (jetOfCoeff _ _ (Pi.single m 1)) j‖ ≤
      outJetSectionPrice (Fintype.card S.output.α) R B := by
  have h := norm_outJetSection_le hconv i (jetOfCoeff _ _ (Pi.single m 1))
  rw [jetCoeff_jetOfCoeff, Pi.norm_single, norm_one, mul_one] at h
  exact (norm_le_pi_norm _ j).trans h

end
end SectionConjecture.LogBound.JointPlan.Centres
