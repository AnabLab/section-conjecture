import Mathlib.Data.Finset.Card
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import SectionConjecture.PartI.ConstantCharts
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Algebraic coefficients from derivation-stable relations
-/

namespace SectionConjecture.Standard.CurveAutDescent

/-- A nonzero subspace of a finite coordinate space that is stable under every
base-field derivation contains a nonzero vector with algebraic coordinates.
This descends a relation in the proof of automorphism descent (N5b of S1). -/
theorem exists_isAlgebraic_mem_of_deriv {K Ω ι : Type*}
    [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] [Finite ι]
    (V : Submodule Ω (ι → Ω)) (hV : V ≠ ⊥)
    (hD : ∀ (D : Derivation K Ω Ω) (v : ι → Ω), v ∈ V → (fun i ↦ D (v i)) ∈ V) :
    ∃ v : ι → Ω, v ∈ V ∧ v ≠ 0 ∧ ∀ i, IsAlgebraic K (v i) := by
  classical
  let := Fintype.ofFinite ι
  let support (v : ι → Ω) : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
  have mem_support (v : ι → Ω) (i : ι) : i ∈ support v ↔ v i ≠ 0 := by
    simp [support]
  have hcard : ∃ n : ℕ, ∃ v ∈ V, v ≠ 0 ∧ (support v).card = n := by
    obtain ⟨v, hv, hne⟩ := V.ne_bot_iff.mp hV
    exact ⟨_, v, hv, hne, rfl⟩
  obtain ⟨v, hv, hne, hmin⟩ := Nat.find_spec hcard
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hne
  let w : ι → Ω := (v j)⁻¹ • v
  have hw : w ∈ V := V.smul_mem _ hv
  have hwj : w j = 1 := by
    change (v j)⁻¹ * v j = 1
    exact inv_mul_cancel₀ hj
  have hw0 : w ≠ 0 := fun h ↦ one_ne_zero (hwj.symm.trans (congrFun h j))
  have deriv_zero (D : Derivation K Ω Ω) : (fun i ↦ D (w i)) = 0 := by
    by_contra hd
    let d : ι → Ω := fun i ↦ D (w i)
    have hsub : support d ⊆ support v := by
      intro i hi
      refine (mem_support v i).mpr (fun h ↦ (mem_support d i).mp hi ?_)
      change D ((v j)⁻¹ * v i) = 0
      rw [h, mul_zero, map_zero]
    have hlt : support d ⊂ support v := by
      refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨j, (mem_support v j).mpr hj, ?_⟩
      intro hj'
      exact (mem_support d j).mp hj' (by simp [d, hwj])
    exact (Nat.not_lt_of_ge (Nat.find_min' hcard ⟨d, hD D w hw, hd, rfl⟩))
      ((Finset.card_lt_card hlt).trans_eq hmin)
  refine ⟨w, hw, hw0, fun i ↦ ?_⟩
  exact OAI.NumberTheory.Transcendence.FieldDerivation.isAlgebraic_iff_deriv_zero.mpr
    (fun D ↦ congrFun (deriv_zero D) i)

end SectionConjecture.Standard.CurveAutDescent

namespace SectionConjecture.Standard.CurveAutDescent

open SectionConjecture.ConstantExtension
open scoped TensorProduct

set_option maxHeartbeats 400000 in
/-- A function on a scalar extension killed by all derivations of the new constants
is defined over a finite extension of the original constants. The space of coefficient pairs
representing the numerator and denominator is stable under derivation.
This is the function-field step in descending automorphisms in N5b of S1. -/
theorem exists_fraction_of_deriv_zero {K F Ω M : Type}
    [Field K] [Field F] [Algebra K F] [Field Ω] [CharZero Ω] [Algebra K Ω]
    [Field M] [Algebra Ω M] [Algebra K M] [IsScalarTower K Ω M]
    [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]
    [IsFractionRing (Ω ⊗[K] F) M] [IsDomain (Ω ⊗[K] F)]
    (y : M)
    (h : ∀ D : Derivation K Ω Ω, ∃ d : Derivation K M M,
      (∀ a, d (algebraMap Ω M a) = algebraMap Ω M (D a)) ∧
      (∀ x : F, d (inc (K := K) Ω M x) = 0) ∧ d y = 0) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      y ∈ IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M)) := by
  classical
  let A := Ω ⊗[K] F
  let j : F →+* M := inc (K := K) Ω M
  let g : A →ₐ[Ω] M := IsScalarTower.toAlgHom Ω A M
  have hg : Function.Injective g := IsFractionRing.injective A M
  obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective A y
  have hden' : g den ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hden
  let b := Module.Basis.ofVectorSpace K F
  let B := b.baseChange Ω
  let s := (B.repr num).support ∪ (B.repr den).support
  let f : (s → Ω) →ₗ[Ω] M :=
    Fintype.linearCombination Ω (fun i : s ↦ j (b i))
  have hBg (i : Module.Basis.ofVectorSpaceIndex K F) : g (B i) = j (b i) := by
    rw [Module.Basis.baseChange_apply]
    rfl
  have hf_injective : Function.Injective f := by
    have hB : LinearIndependent Ω (fun i : s ↦ g (B i)) :=
      (B.linearIndependent.comp ((↑) : s → Module.Basis.ofVectorSpaceIndex K F)
        Subtype.val_injective).map' g.toLinearMap (LinearMap.ker_eq_bot.mpr hg)
    apply LinearIndependent.fintypeLinearCombination_injective
    simpa only [hBg] using hB
  have hf_repr (a : A) (ha : (B.repr a).support ⊆ s) :
      f (fun i : s ↦ B.repr a i) = g a := by
    have hx : B.repr a ∈ Finsupp.supported Ω Ω (↑s : Set _) :=
      (Finsupp.mem_supported Ω (B.repr a)).mpr ha
    have he := Finsupp.linearCombination_apply_of_mem_supported Ω (v := B) hx
    rw [B.linearCombination_repr] at he
    unfold f
    rw [Fintype.linearCombination_apply,
      Finset.sum_coe_sort s (fun i ↦ B.repr a i • j (b i))]
    conv_rhs => rw [he, map_sum]
    simp only [map_smul, hBg]
  let left : (s ⊕ s → Ω) →ₗ[Ω] M := f.comp (LinearMap.funLeft Ω Ω Sum.inl)
  let right : (s ⊕ s → Ω) →ₗ[Ω] M := f.comp (LinearMap.funLeft Ω Ω Sum.inr)
  let V := LinearMap.ker (left - y • right)
  have mem_V (v : s ⊕ s → Ω) : v ∈ V ↔ left v = y * right v := by
    change left v - y * right v = 0 ↔ _
    exact sub_eq_zero
  have hV : V ≠ ⊥ := by
    let v : s ⊕ s → Ω := Sum.elim (fun i : s ↦ B.repr num i) (fun i : s ↦ B.repr den i)
    have hv₁ : left v = g num := by
      change f (fun i : s ↦ B.repr num i) = g num
      exact hf_repr num Finset.subset_union_left
    have hv₂ : right v = g den := by
      change f (fun i : s ↦ B.repr den i) = g den
      exact hf_repr den Finset.subset_union_right
    refine V.ne_bot_iff.mpr ⟨v, (mem_V v).mpr ?_, fun hz ↦ hden' ?_⟩
    · rw [hv₁, hv₂]
      exact (div_eq_iff hden').mp hfrac
    · rw [← hv₂, hz, map_zero]
  have hVderiv (D : Derivation K Ω Ω) (v : s ⊕ s → Ω) (hv : v ∈ V) :
      (fun i ↦ D (v i)) ∈ V := by
    obtain ⟨d, hconst, hF, hy⟩ := h D
    have hdF (x : F) : d (j x) = 0 := hF x
    have hd (c : s → Ω) : d (f c) = f (fun i ↦ D (c i)) := by
      simp only [f, Fintype.linearCombination_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Algebra.smul_def, Derivation.leibniz, hconst, hdF, Algebra.algebraMap_self_apply,
        mul_zero, zero_add]
      exact mul_comm _ _
    apply (mem_V _).mpr
    change f (fun i ↦ D (v (.inl i))) = y * f (fun i ↦ D (v (.inr i)))
    rw [← hd, ← hd]
    change d (left v) = y * d (right v)
    rw [(mem_V v).mp hv, d.leibniz, hy, smul_zero, add_zero, smul_eq_mul]
  obtain ⟨v, hv, hv0, halg⟩ := exists_isAlgebraic_mem_of_deriv V hV hVderiv
  have hr : right v ≠ 0 := by
    intro hr
    have hl : left v = 0 := by rw [(mem_V _).mp hv, hr, mul_zero]
    have hl' : (fun i : s ↦ v (.inl i)) = 0 := hf_injective (hl.trans (map_zero f).symm)
    have hr' : (fun i : s ↦ v (.inr i)) = 0 := hf_injective (hr.trans (map_zero f).symm)
    apply hv0
    funext i
    rcases i with i | i
    · exact congrFun hl' i
    · exact congrFun hr' i
  let L := IntermediateField.adjoin K (Set.range v)
  have : Finite (Set.range v) := (Set.finite_range v).to_subtype
  let E := IntermediateField.adjoin L (Set.range j)
  have hf_mem (c : s → Ω) (hc : ∀ i, c i ∈ L) : f c ∈ E := by
    simp only [f, Fintype.linearCombination_apply, Algebra.smul_def]
    refine E.sum_mem fun i _ ↦ ?_
    exact E.mul_mem (E.algebraMap_mem (⟨c i, hc i⟩ : L))
      (IntermediateField.subset_adjoin L (Set.range j) ⟨b i, rfl⟩)
  refine ⟨L, IntermediateField.finiteDimensional_adjoin (fun x ⟨i, hi⟩ ↦
    hi ▸ (halg i).isIntegral), ?_⟩
  have hdiv : left v / right v = y :=
    (div_eq_iff hr).mpr ((mem_V v).mp hv)
  rw [← hdiv]
  exact E.div_mem
    (hf_mem (fun i ↦ v (.inl i)) (fun i ↦ IntermediateField.subset_adjoin K _ ⟨.inl i, rfl⟩))
    (hf_mem (fun i ↦ v (.inr i)) (fun i ↦ IntermediateField.subset_adjoin K _ ⟨.inr i, rfl⟩))

end SectionConjecture.Standard.CurveAutDescent

namespace SectionConjecture.Standard.CurveAutDescent

open SectionConjecture.ConstantExtension
open scoped TensorProduct

private theorem mem_adjoin_of_constants_le {K Ω M : Type}
    [Field K] [Field Ω] [Algebra K Ω] [Field M] [Algebra Ω M]
    {L L' : IntermediateField K Ω} (hle : L ≤ L') (s : Set M) {x : M}
    (hx : x ∈ IntermediateField.adjoin L s) : x ∈ IntermediateField.adjoin L' s := by
  change x ∈ (IntermediateField.adjoin L s).toSubfield at hx
  change x ∈ (IntermediateField.adjoin L' s).toSubfield
  rw [IntermediateField.adjoin_toSubfield] at hx ⊢
  apply Subfield.closure_mono _ hx
  refine Set.union_subset_union ?_ (Set.Subset.refl _)
  rintro _ ⟨a, rfl⟩
  exact ⟨IntermediateField.inclusion hle a, rfl⟩

set_option maxHeartbeats 400000 in
/-- It suffices to descend the images of a finite generating set and their images
under the inverse. The resulting finite extension descends both maps in N5b of S1. -/
theorem exists_common_field {K F Ω M : Type}
    [Field K] [Field F] [Algebra K F] [Field Ω] [Algebra K Ω]
    [Field M] [Algebra Ω M] [Algebra K M] [IsScalarTower K Ω M]
    [Algebra (Ω ⊗[K] F) M] [IsScalarTower Ω (Ω ⊗[K] F) M]
    (hF : IsCurveFunctionField K F) (σ : M ≃ₐ[Ω] M)
    (h : ∀ (τ : M ≃ₐ[Ω] M) (x : F), ∃ L : IntermediateField K Ω,
      FiniteDimensional K L ∧ τ (inc (K := K) Ω M x) ∈
        IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M))) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      (∀ x : F, σ (inc (K := K) Ω M x) ∈
        IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M))) ∧
      (∀ x : F, σ.symm (inc (K := K) Ω M x) ∈
        IntermediateField.adjoin L (Set.range (inc (K := K) Ω M : F →+* M))) := by
  classical
  let j : F →+* M := inc (K := K) Ω M
  let E (L : IntermediateField K Ω) := IntermediateField.adjoin L (Set.range j)
  have mono {L L' : IntermediateField K Ω} (hle : L ≤ L') {x : M}
      (hx : x ∈ E L) : x ∈ E L' :=
    mem_adjoin_of_constants_le hle (Set.range j) hx
  have collect (s : Finset F) : ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧
      ∀ x ∈ s, σ (j x) ∈ E L ∧ σ.symm (j x) ∈ E L := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, fun x hx ↦ (Finset.notMem_empty x hx).elim⟩
    | @insert a s _ ih =>
      obtain ⟨L₀, hL₀, hs⟩ := ih
      obtain ⟨L₁, hL₁, h₁⟩ := h σ a
      obtain ⟨L₂, hL₂, h₂⟩ := h σ.symm a
      have hfin : FiniteDimensional K (L₀ ⊔ L₁ ⊔ L₂ : IntermediateField K Ω) := by
        let := hL₀
        let := hL₁
        let := hL₂
        infer_instance
      let L := L₀ ⊔ L₁ ⊔ L₂
      have h₀le : L₀ ≤ L := (le_sup_left : L₀ ≤ L₀ ⊔ L₁).trans le_sup_left
      have h₁le : L₁ ≤ L := (le_sup_right : L₁ ≤ L₀ ⊔ L₁).trans le_sup_left
      have h₂le : L₂ ≤ L := le_sup_right
      refine ⟨L, hfin, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨mono h₁le h₁, mono h₂le h₂⟩
      · exact ⟨mono h₀le (hs x hx).1, mono h₀le (hs x hx).2⟩
  obtain ⟨s, hs⟩ := hF.fg
  obtain ⟨L, hL, hgen⟩ := collect s
  have : IsScalarTower K (Ω ⊗[K] F) M := IsScalarTower.to₁₃₄ K Ω (Ω ⊗[K] F) M
  let j₀ : F →ₐ[K] M :=
    (IsScalarTower.toAlgHom K (Ω ⊗[K] F) M).comp Algebra.TensorProduct.includeRight
  have on_field (τ : M ≃ₐ[Ω] M)
      (hτ : ∀ x ∈ s, τ (j x) ∈ E L) (x : F) : τ (j x) ∈ E L := by
    let f : F →ₐ[K] M := (τ.toAlgHom.restrictScalars K).comp j₀
    let E₀ : IntermediateField K M := (E L).restrictScalars K
    have hle : IntermediateField.adjoin K (s : Set F) ≤ E₀.comap f :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx ↦ hτ x hx)
    exact hle (by rw [hs]; trivial)
  exact ⟨L, hL, on_field σ (fun x hx ↦ (hgen x hx).1),
    on_field σ.symm (fun x hx ↦ (hgen x hx).2)⟩

end SectionConjecture.Standard.CurveAutDescent
