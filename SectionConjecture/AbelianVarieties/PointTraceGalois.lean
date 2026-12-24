import SectionConjecture.AbelianVarieties.PointTrace

/-!
# Traces of points under automorphisms of `ℂ_p`

`Tr_{K/k} P` is fixed by every automorphism of `ℂ_p/k` (`CpExt.pointTrace_map`), and it is the
sum of the conjugates of `P` under any automorphisms `σ_τ` extending the embeddings `τ : K → ℂ_p`
(`CpExt.pointTrace_eq_sum`). `AddSubgroup.map_eq_self_of_nsmul_add` is the group theory that
makes a point fixed once `c` times it is fixed up to torsion.
-/

noncomputable section

namespace SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- `Tr_{K/k} P` is fixed by every automorphism of `ℂ_p/k`. -/
theorem pointTrace_map (B : SAV.AbVar k) (K : IntermediateField k ℂ_[p])
    [Fintype (K →ₐ[k] ℂ_[p])] (x : B.Point K) (ρ : ℂ_[p] ≃ₐ[k] ℂ_[p]) :
    B.map (ρ : ℂ_[p] →ₐ[k] ℂ_[p]) (pointTrace p B K x) = pointTrace p B K x := by
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply, map_sum]
  let c : (K →ₐ[k] ℂ_[p]) → (K →ₐ[k] ℂ_[p]) := fun τ ↦ (ρ : ℂ_[p] →ₐ[k] ℂ_[p]).comp τ
  have hbij : Function.Bijective c :=
    ⟨fun τ τ' hτ ↦ AlgHom.ext fun z ↦ ρ.injective (AlgHom.congr_fun hτ z),
      fun τ ↦ ⟨(ρ.symm : ℂ_[p] →ₐ[k] ℂ_[p]).comp τ,
        AlgHom.ext fun z ↦ ρ.apply_symm_apply (τ z)⟩⟩
  exact Fintype.sum_bijective c hbij _ _ fun τ ↦
    (B.map_comp (ρ : ℂ_[p] →ₐ[k] ℂ_[p]) τ x).symm

/-- `Tr_{K/k} P = ∑_τ σ_τ(P)` for automorphisms `σ_τ` of `ℂ_p/k` extending the embeddings
`τ : K → ℂ_p`. -/
theorem pointTrace_eq_sum (B : SAV.AbVar k) (K : IntermediateField k ℂ_[p])
    [Fintype (K →ₐ[k] ℂ_[p])] (σ : (K →ₐ[k] ℂ_[p]) → ℂ_[p] ≃ₐ[k] ℂ_[p])
    (hσ : ∀ τ, (σ τ : ℂ_[p] →ₐ[k] ℂ_[p]).comp K.val = τ) (x : B.Point K) :
    pointTrace p B K x = ∑ τ, B.map (σ τ : ℂ_[p] →ₐ[k] ℂ_[p]) (B.map K.val x) := by
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← B.map_comp, hσ τ]

end SectionConjecture.CpExt

/-- Let `N` be a torsion-free subgroup of `G` mapped into itself by `f`, and `P = c • Y + T`
with `Y ∈ N`, `c > 0` and `T` torsion. If `f` fixes `P`, it fixes `Y`. -/
theorem AddSubgroup.map_eq_self_of_nsmul_add {G : Type*} [AddCommGroup G] (N : AddSubgroup G)
    (hN : ∀ z ∈ N, ∀ n : ℕ, 0 < n → n • z = 0 → z = 0) (f : G →+ G) (hfN : ∀ z ∈ N, f z ∈ N)
    {P Y T : G} {c m : ℕ} (hc : 0 < c) (hm : 0 < m) (hP : P = c • Y + T) (hT : m • T = 0)
    (hf : f P = P) (hY : Y ∈ N) : f Y = Y := by
  have h₁ : f (c • Y) - c • Y = f P - P - (f T - T) := by
    rw [hP, map_add]
    abel
  rw [hf, sub_self, zero_sub] at h₁
  have h₂ : c • (f Y - Y) = -(f T - T) := by rw [smul_sub, ← map_nsmul, h₁]
  have hn : (m * c) • (f Y - Y) = 0 := by
    rw [mul_smul, h₂, smul_neg, smul_sub, ← map_nsmul, hT, map_zero, sub_zero, neg_zero]
  exact sub_eq_zero.mp (hN _ (sub_mem (hfN Y hY) hY) _ (Nat.mul_pos hm hc) hn)
