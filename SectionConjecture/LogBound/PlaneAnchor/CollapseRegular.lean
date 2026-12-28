import SectionConjecture.LogBound.PlaneAnchor.ContinuedFiber
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveFiltration

/-!
# The regular adjoints on the central subspace

The de Rham calculation gives one implication. A class of the central
cone whose lift uses only regular adjoints is holomorphic. In the
original marking this suffices both to identify the filtration on the
kernel of the logarithm and to span its quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix Module OAI.NumberTheory.Transcendence Groups PeriodBounds.FlagInterpolation

variable {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]

/-- Use the regular labels in the given smooth marking. -/
def regularDegrees (S : Finset n) (i : n) : ℤ := if i ∈ S then 1 else 0

theorem regular_flag (S : Finset n) (U : Matrix n n ℂ) (hu : IsUnit U) :
    let F := push U (std (regularDegrees S))
    Antitone F ∧ F 0 = ⊤ ∧ F 2 = ⊥ ∧ finrank ℂ (F 1) = S.card := by
  have ind : LinearIndependent ℂ (fun k : S => U.col k) :=
    (Matrix.linearIndependent_cols_of_isUnit hu).comp _ Subtype.val_injective
  let V := Submodule.span ℂ (Set.range fun k : S => U.col k)
  have dim : finrank ℂ V = S.card := by
    unfold V
    rw [finrank_span_eq_card ind, Fintype.card_coe]
  have eq : V = push U (std (regularDegrees S)) 1 :=
    PlaneTest.ProjectiveFiltration.eq_push_one hu dim
      (fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  refine ⟨fun _ _ h => Submodule.map_mono (anti_std h), ?_, ?_, eq ▸ dim⟩
  · have ht : std (R := ℂ) (regularDegrees S) 0 = ⊤ := std_top.mpr fun i => by
      unfold regularDegrees
      split <;> decide
    change Submodule.map U.mulVecLin _ = _
    rw [ht, Submodule.map_top, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr hu
  · have hb : std (R := ℂ) (regularDegrees S) 2 = ⊥ := std_bot.mpr fun i => by
      unfold regularDegrees
      split <;> decide
    change Submodule.map U.mulVecLin _ = _
    rw [hb, Submodule.map_bot]

/-- Pull back a period in the intersection along the central period
matrix. The equality of the two period products and cancellation of U
recover its actual de Rham coefficients. -/
theorem regular_preimage (X : MHS c) (U : Matrix n n ℂ) (hu : IsUnit U)
    (B K : Matrix n c ℂ) (P : GL c ℂ) (S : Finset n)
    (period : U * K = B * P.val)
    (regular : ∀ v, K *ᵥ v ∈ std (regularDegrees S) 1 → P.val *ᵥ v ∈ X.F 1) :
    LinearMap.range B.mulVecLin ⊓ push U (std (regularDegrees S)) 1 ≤
      (X.F 1).map B.mulVecLin := by
  rintro _ ⟨⟨x, rfl⟩, y, hy, h⟩
  obtain ⟨v, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr P.isUnit) x
  have hv : K *ᵥ v = y := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hu
    rw [Matrix.mulVec_mulVec, period, ← Matrix.mulVec_mulVec]
    exact h.symm
  exact ⟨_, regular v (hv.symm ▸ hy), rfl⟩

omit [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c] in
private theorem image_dim (B : (c → ℂ) →ₗ[ℂ] (n → ℂ)) (inj : Function.Injective B)
    (V : Submodule ℂ (c → ℂ)) : finrank ℂ (V.map B) = finrank ℂ V := by
  conv_lhs => rw [← V.range_subtype, ← LinearMap.range_comp]
  exact LinearMap.finrank_range_of_inj (inj.comp V.subtype_injective)

omit [DecidableEq n] in
/-- Counting in this direction avoids choosing an inverse to a
residue matrix or lifting individual holomorphic central classes. -/
theorem regular_cover (X : MHS c)
    (dim : 2 * finrank ℂ (X.F 1) + finrank ℂ (X.W 0) = Fintype.card c)
    (A : Module.End ℂ (n → ℂ)) (B : (c → ℂ) →ₗ[ℂ] (n → ℂ))
    (inj : Function.Injective B) (im : LinearMap.range B = LinearMap.ker A)
    (graph : (X.W 0).map B = LinearMap.range A)
    (U : Submodule ℂ (n → ℂ)) (half : 2 * finrank ℂ U = Fintype.card n)
    (reg : LinearMap.range B ⊓ U ≤ (X.F 1).map B) :
    LinearMap.ker A ⊔ U = ⊤ ∧ (X.F 1).map B = LinearMap.ker A ⊓ U := by
  rw [im] at reg
  have rk := A.finrank_range_add_finrank_ker
  rw [← graph, image_dim B inj, ← im, LinearMap.finrank_range_of_inj inj,
    finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at rk
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker A) U
  have ker : finrank ℂ (LinearMap.ker A) = Fintype.card c := by
    rw [← im, LinearMap.finrank_range_of_inj inj, finrank_fintype_fun_eq_card]
  have sub := Submodule.finrank_mono reg
  have le := Submodule.finrank_le (LinearMap.ker A ⊔ U)
  rw [finrank_fintype_fun_eq_card] at le
  rw [image_dim B inj] at sub
  constructor
  · apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_top, finrank_fintype_fun_eq_card]
    omega
  · symm
    apply Submodule.eq_of_le_of_finrank_eq reg
    rw [image_dim B inj]
    omega

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
