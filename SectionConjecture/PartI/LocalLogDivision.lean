import SectionConjecture.PartI.LogBounded
import SectionConjecture.PartI.LocalPointDivision

/-!
# Division in the local logarithm lattice

For the last step of Lemma 2.2 (draft §2, `intnorms.tex` l.219–228), it suffices
to control the logarithm image inside its own `ℚ_[p]`-span.
-/

open Topology

namespace SectionConjecture.AV.Local

variable (p : ℕ) [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  [FiniteDimensional ℚ_[p] E] (S : AddSubgroup E) (hS : IsClosed (S : Set E))

include hS in
/-- A closed additive subgroup contains a ball about zero in its span, as needed for
the logarithm lattice in Lemma 2.2 (draft §2, `intnorms.tex` l.219–224). -/
private lemma exists_ball_in_span :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Submodule.span ℚ_[p] (S : Set E), ‖w‖ ≤ r → w ∈ S := by
  have hsmul (x : E) (hx : x ∈ S) (a : ℤ_[p]) : (a : ℚ_[p]) • x ∈ S := by
    refine PadicInt.denseRange_natCast.induction_on a ?_ fun n ↦ ?_
    · exact hS.preimage (continuous_subtype_val.smul continuous_const)
    · rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
      exact S.nsmul_mem hx n
  let W := Submodule.span ℚ_[p] (S : Set E)
  obtain ⟨t, ht, hspan, hlin⟩ := exists_linearIndependent ℚ_[p] ((↑) ⁻¹' (S : Set E) : Set W)
  let := hlin.setFinite.fintype
  let b : Module.Basis t ℚ_[p] W := Module.Basis.mk hlin (by
    rw [Subtype.range_coe, hspan]
    exact Submodule.span_span_coe_preimage.ge)
  have hb (i : t) : (b i : E) ∈ S := by
    simp only [b, Module.Basis.mk_apply]
    exact ht i.property
  have hU : b.equivFun ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (0 : W) := by
    apply (continuous_equivFun_basis b).continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact Metric.closedBall_mem_nhds _ zero_lt_one
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  refine ⟨r, hr, fun w hw hnorm ↦ ?_⟩
  let v : W := ⟨w, hw⟩
  have hv : ‖b.equivFun v‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (hsub (mem_closedBall_zero_iff.mpr hnorm))
  change (v : E) ∈ S
  rw [← b.sum_equivFun v, Submodule.coe_sum]
  refine S.sum_mem fun i _ ↦ ?_
  rw [Submodule.coe_smul]
  exact hsmul _ (hb i) ⟨b.equivFun v i, (norm_le_pi_norm _ i).trans hv⟩

include hS in
/-- **Division in the logarithm lattice** (Lemma 2.2, draft §2, `intnorms.tex` l.223–228).
One radius works for every power of `p` in a closed additive subgroup. -/
theorem exists_p_pow_division :
    ∃ r : ℝ, 0 < r ∧ ∀ (m : ℕ) (x : E), x ∈ S → ‖x‖ ≤ ‖(p : ℚ_[p])‖ ^ m * r →
      ∃ y ∈ S, (p ^ m : ℕ) • y = x := by
  obtain ⟨r, hr, hball⟩ := exists_ball_in_span p S hS
  refine ⟨r, hr, fun m x hx hnorm ↦ ?_⟩
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨((p : ℚ_[p]) ^ m)⁻¹ • x, hball _ ?_ ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  · rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr hp) m)]
    exact hnorm
  · rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow, smul_inv_smul₀ (pow_ne_zero m hp)]

end SectionConjecture.AV.Local
