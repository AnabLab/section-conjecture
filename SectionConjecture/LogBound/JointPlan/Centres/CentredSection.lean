import SectionConjecture.LogBound.JointPlan.Centres.CentredEntries
import SectionConjecture.LogBound.JointPlan.Centres.BoundedCopy

/-!
# Centred coordinates of the scalar jet section

In these coordinates the section is extension by zero of the
logarithmic jet. Multiplying this polynomial by the full input
polynomial commutes with the simultaneous change of centres.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc arc' : Bool} {b : Location A arc} {b' : Location A arc'}
    (E : Extension b) (E' : Extension b') (i : Fin R)

theorem centredOut_outJetSection_low (x : Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    (l : S.output.α) (hl : (A.outputColumns l).val.degree < i.val + 1) :
    centredOut A E.output (outJetSection E i x) l =
      jetCoeff _ _ ((E.outputChange i).symm x) ⟨(A.outputColumns l).val, hl⟩ := by
  have eq : Ambient.taylor (i.val + 1) E.output (Extension.out A (outJetSection E i x)) =
      (E.outputChange i).symm x := by
    apply (E.outputChange i).injective
    rw [AlgEquiv.apply_symm_apply]
    exact outJet_outJetSection E i x
  rw [← eq, ← JetHeight.proj_shift, jetCoeff_proj] <;> rfl

/-- The section does not amplify errors measured in normalized log jets. -/
theorem centredOut_outJetSection_diff {η : ℝ} (hη : 0 ≤ η)
    {x x' : Ambient.Space ℂ A.outputVariables.α (i.val + 1)}
    (hd : JetBound η ((E'.outputChange i).symm x' - (E.outputChange i).symm x)) :
    ‖centredOut A E'.output (outJetSection E' i x') -
      centredOut A E.output (outJetSection E i x)‖ ≤ η := by
  refine (pi_norm_le_iff_of_nonneg hη).mpr fun l => ?_
  rw [Pi.sub_apply]
  rcases lt_or_ge (A.outputColumns l).val.degree (i.val + 1) with hl | hl
  · rw [centredOut_outJetSection_low E' i x' l hl, centredOut_outJetSection_low E i x l hl]
    have h := (jetBound_iff _).mp hd ⟨(A.outputColumns l).val, hl⟩
    rw [map_sub, Pi.sub_apply] at h
    exact h
  · rw [centredOut_outJetSection_high E' i x' l hl, centredOut_outJetSection_high E i x l hl,
      sub_zero, norm_zero]
    exact hη

theorem Extension.shift_endpoint (p : MvPolynomial (Fin h) ℂ) :
    Extension.shift E.output (rename A.endpointSlot p) =
      rename A.endpointSlot (Extension.shift E.endpoint p) := by
  simp only [Extension.shift, aeval_rename, comp_aeval_apply]
  apply congrArg (fun f => aeval f p)
  funext j
  simp only [Function.comp_apply, map_add, rename_X, rename_C, E.same] <;> rfl

theorem out_centredOut (z : A.outputVariables.α → ℂ) (o : S.output.α → ℂ) :
    Extension.out A (centredOut A z o) = Extension.shift z (Extension.out A o) :=
  Outputs.out_readPoly A _ ((Extension.totalDegree_shift_le z _).trans_lt
    (totalDegree_out_lt A A.order_pos o))

/-- The actual copy uses the whole input polynomial, also in the
coefficients above the jet cutoff. -/
theorem centredOut_section_mul (x : Ambient.Space ℂ A.outputVariables.α (i.val + 1))
    (p : MvPolynomial A.outputVariables.α ℂ) (hp : p.totalDegree ≤ R - 1) :
    centredOut A E.output (Outputs.readPoly A (Extension.out A (outJetSection E i x) * p)) =
      Outputs.readPoly A (Extension.out A (centredOut A E.output (outJetSection E i x)) *
        Extension.shift E.output p) := by
  have hd : (Extension.out A (outJetSection E i x) * p).totalDegree < 2 * R - 1 := by
    refine (totalDegree_mul _ _).trans_lt ?_
    have := totalDegree_outJetSection E i x
    omega
  change Outputs.readPoly A (Extension.shift E.output (Extension.out A
    (Outputs.readPoly A (Extension.out A (outJetSection E i x) * p)))) = _
  rw [Outputs.out_readPoly A _ hd, map_mul, out_centredOut]

end SectionConjecture.LogBound.JointPlan.Centres
