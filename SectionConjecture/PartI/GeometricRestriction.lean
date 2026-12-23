import SectionConjecture.PartI.GeometricBaseChange
import SectionConjecture.PartI.PointSection

/-!
# Lifting geometric automorphisms after extension of constants

For draft Corollary 9.4 (`cor:full`), a geometric automorphism in the pointed subgroup
extends to the local function field's algebraic closure, fixing the local constants.
Specialization preserves linear independence, so multiplication embeds the tensor product
of the original algebraic closure with the new constants. Extend the automorphism of
the tensor product across the algebraic closure.
-/

namespace SectionConjecture

open scoped TensorProduct

/-- An automorphism of one tensor factor extends over the other when tensor
multiplication is injective. The resulting automorphism fixes the field generated
by the other factor and the fixed elements of the first factor. -/
theorem exists_extend_of_injective_tensor
    {κ A C L M : Type*} [Field κ] [Field A] [Field C] [Field L] [Field M]
    [Algebra κ A] [Algebra κ C] [Algebra κ M] [Algebra L M] [Normal L M] [IsAlgClosed M]
    (e : A →ₐ[κ] M) (i : C →ₐ[κ] M) (σ : A ≃ₐ[κ] A)
    (hinj : Function.Injective (Algebra.TensorProduct.lift e i (fun _ _ ↦ mul_comm _ _)))
    (hL : (algebraMap L M).fieldRange ≤ i.toRingHom.fieldRange ⊔
      (σ.toRingHom.eqLocusField (RingHom.id A)).map e.toRingHom) :
    ∃ τ : Gal(M / L), (∀ a, τ (e a) = e (σ a)) ∧ ∀ c, τ (i c) = i c := by
  let m : A ⊗[κ] C →+* M := (Algebra.TensorProduct.lift e i (fun _ _ ↦ mul_comm _ _)).toRingHom
  let r : A ⊗[κ] C ≃+* m.range := RingEquiv.ofBijective m.rangeRestrict
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), m.rangeRestrict_surjective⟩
  let t := Algebra.TensorProduct.congr σ (AlgEquiv.refl : C ≃ₐ[κ] C)
  let f : m.range →+* M := m.comp (t.toRingHom.comp r.symm.toRingHom)
  obtain ⟨W, hW, ψ, hψ, hunit⟩ := ValuationSubring.exists_extend m.range f
  have hψm (x : A ⊗[κ] C) : ψ ⟨m x, hW ⟨x, rfl⟩⟩ = m (t x) := by
    refine (hψ (r x)).trans ?_
    change m (t (r.symm (r x))) = m (t x)
    rw [r.symm_apply_apply]
  have hm (a : A) (c : C) : m (a ⊗ₜ[κ] c) = e a * i c :=
    Algebra.TensorProduct.lift_tmul e i (fun _ _ ↦ mul_comm _ _) a c
  have he (a : A) : e a ∈ W := hW ⟨a ⊗ₜ[κ] (1 : C), by rw [hm, map_one, mul_one]⟩
  have hi (c : C) : i c ∈ W := hW ⟨(1 : A) ⊗ₜ[κ] c, by rw [hm, map_one, one_mul]⟩
  have hψe (a : A) : ψ ⟨e a, he a⟩ = e (σ a) := by
    calc
      _ = ψ ⟨m (a ⊗ₜ[κ] (1 : C)), hW ⟨_, rfl⟩⟩ :=
        congrArg ψ (Subtype.ext (show e a = m (a ⊗ₜ[κ] (1 : C)) from by
          rw [hm, map_one, mul_one]))
      _ = m (t (a ⊗ₜ[κ] (1 : C))) := hψm _
      _ = _ := by simp [t, hm]
  have hψi (c : C) : ψ ⟨i c, hi c⟩ = i c := by
    calc
      _ = ψ ⟨m ((1 : A) ⊗ₜ[κ] c), hW ⟨_, rfl⟩⟩ :=
        congrArg ψ (Subtype.ext (show i c = m ((1 : A) ⊗ₜ[κ] c) from by
          rw [hm, map_one, one_mul]))
      _ = m (t ((1 : A) ⊗ₜ[κ] c)) := hψm _
      _ = _ := by simp [t, hm]
  let P : Subfield M :=
    { carrier := {x | ∃ hx : x ∈ W, ψ ⟨x, hx⟩ = x}
      zero_mem' := ⟨W.zero_mem, map_zero ψ⟩
      one_mem' := ⟨W.one_mem, map_one ψ⟩
      add_mem' := by
        intro x y
        rintro ⟨hx, hψx⟩ ⟨hy, hψy⟩
        refine ⟨add_mem hx hy, ?_⟩
        change ψ ((⟨x, hx⟩ : W) + ⟨y, hy⟩) = x + y
        rw [map_add, hψx, hψy]
      mul_mem' := by
        intro x y
        rintro ⟨hx, hψx⟩ ⟨hy, hψy⟩
        refine ⟨mul_mem hx hy, ?_⟩
        change ψ ((⟨x, hx⟩ : W) * ⟨y, hy⟩) = x * y
        rw [map_mul, hψx, hψy]
      neg_mem' := by
        intro x
        rintro ⟨hx, hψx⟩
        refine ⟨neg_mem hx, ?_⟩
        change ψ (-(⟨x, hx⟩ : W)) = -x
        rw [map_neg, hψx]
      inv_mem' := by
        intro x
        rintro ⟨hx, hψx⟩
        by_cases h0 : x = 0
        · subst x
          rw [inv_zero]
          exact ⟨W.zero_mem, map_zero ψ⟩
        obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp
          (hunit ⟨x, hx⟩ (fun heq ↦ h0 (hψx.symm.trans heq)))
        have hyv : (y : M) = x⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
        have hψy : ψ y = x⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          have hh := congrArg ψ hy
          rwa [map_mul, hψx, map_one] at hh
        refine ⟨hyv ▸ y.2, ?_⟩
        exact (congrArg ψ (Subtype.ext hyv.symm)).trans hψy }
  have hPl : (algebraMap L M).fieldRange ≤ P := hL.trans (sup_le
    (by rintro _ ⟨c, rfl⟩; exact ⟨hi c, hψi c⟩)
    (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.mp hx
      exact ⟨he a, (hψe a).trans (congrArg e ha)⟩))
  have hLW (l : L) : algebraMap L M l ∈ W := (hPl ⟨l, rfl⟩).choose
  let iLW : L →+* W := (algebraMap L M).codRestrict W.toSubring hLW
  have hMW (x : M) : x ∈ W :=
    LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq iLW (RingHom.id M) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral (R := L) x))
  let τ : M →ₐ[L] M :=
    { toRingHom := ψ.comp ((RingHom.id M).codRestrict W.toSubring hMW)
      commutes' := fun l ↦ (hPl ⟨l, rfl⟩).choose_spec }
  exact ⟨AlgEquiv.ofBijective τ (τ.normal_bijective L M M), hψe, hψi⟩

/-- A linear combination over the larger constants descends when its value is
in the image of the original field. -/
private theorem mem_span_of_mem_image_span {κ κ' A M : Type}
    [Field κ] [Field κ'] [Field A] [Field M] [Algebra κ A] [Algebra κ' M]
    [IsAlgClosed κ] [IsAlgClosed A] (i : κ →+* κ') (e : A →+* M)
    (hi : (algebraMap κ' M).comp i = e.comp (algebraMap κ A))
    (htr : Algebra.trdeg κ A = 1) {z : A} (hz : Transcendental κ' (e z))
    (S : Set A) {x : A} (hx : e x ∈ Submodule.span κ' (e '' S)) :
    x ∈ Submodule.span κ S := by
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨n, c, u, hu⟩ := Submodule.mem_span_set'.mp hx
  have hre (j : Fin n) : ∃ a ∈ S, e a = u j := (u j).2
  choose v hv hev using hre
  have hsum : ∑ j, algebraMap κ' M (c j) * e (v j) = e x := by
    simpa only [hev, Algebra.smul_def] using hu
  have hnorm : ∑ j, algebraMap κ' M (c j) * e (v j / x) = 1 := by
    simp_rw [map_div₀, ← mul_div_assoc]
    rw [← Finset.sum_div, hsum, div_self ((map_ne_zero e).mpr hx0)]
  obtain ⟨d, hd⟩ := GeometricBaseChange.exists_specialization i e hi htr hz c
    (fun j ↦ v j / x) hnorm
  simp_rw [← mul_div_assoc] at hd
  rw [← Finset.sum_div, div_eq_iff hx0, one_mul] at hd
  exact Submodule.mem_span_set'.mpr
    ⟨n, d, fun j ↦ ⟨v j, hv j⟩, by simpa only [Algebra.smul_def] using hd⟩

/-- Linear independence is preserved by extension of the constants in the
one-variable comparison. -/
theorem linearIndependent_after_baseChange_of_trdeg_one {κ κ' A M : Type}
    [Field κ] [Field κ'] [Field A] [Field M] [Algebra κ A] [Algebra κ' M]
    [IsAlgClosed κ] [IsAlgClosed A] (i : κ →+* κ') (e : A →+* M)
    (hi : (algebraMap κ' M).comp i = e.comp (algebraMap κ A))
    (htr : Algebra.trdeg κ A = 1) {z : A} (hz : Transcendental κ' (e z))
    {ι : Type*} {v : ι → A} (hv : LinearIndependent κ v) :
    LinearIndependent κ' (fun a ↦ e (v a)) := by
  rw [linearIndependent_iff_notMem_span] at hv ⊢
  intro a ha
  have hmem : e (v a) ∈ Submodule.span κ' (e '' (v '' (Set.univ \ {a}))) := by
    rwa [Set.image_image]
  exact hv a (mem_span_of_mem_image_span i e hi htr hz _ hmem)

/-- Geometric automorphisms of the pointed cover lift after an injective constant
base change. Draft Corollary 9.4 (`cor:full`). -/
private theorem geometric_restriction_surjective_of_tensor_injective
    {K F k L : Type} [Field K] [Field F] [Algebra K F] [Field k] [Field L] [Algebra k L]
    [Algebra (Kbar K F) (Kbar k L)] [Algebra (Kbar K F) (Ω L)]
    [IsScalarTower (Kbar K F) (Kbar k L) (Ω L)]
    (H : OpenSubgroup (Pi1 K F)) (e : Ω F →ₐ[Kbar K F] Ω L)
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hj : ∀ σ x, e (j σ x) = σ (e x))
    (h : (algebraMap L (Ω L)).fieldRange = (algebraMap k (Ω L)).fieldRange ⊔
      (IntermediateField.fixedField
        (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield.map e.toRingHom)
    (hinj : Function.Injective (Algebra.TensorProduct.lift e
      (IsScalarTower.toAlgHom (Kbar K F) (Kbar k L) (Ω L)) (fun _ _ ↦ mul_comm _ _))) :
    ∀ σ ∈ (res K F).ker, (σ : Pi1 K F) ∈ H → ∃ τ ∈ (res k L).ker, j τ = σ := by
  intro σ hσ hσH
  let σ' : Ω F ≃ₐ[Kbar K F] Ω F :=
    { σ.toRingEquiv with
      commutes' := fun a ↦ by
        change σ (a : Ω F) = a
        rw [← res_apply_coe K F σ a, MonoidHom.mem_ker.mp hσ]
        rfl }
  let i := IsScalarTower.toAlgHom (Kbar K F) (Kbar k L) (Ω L)
  have hL : (algebraMap L (Ω L)).fieldRange ≤ i.toRingHom.fieldRange ⊔
      (σ'.toRingHom.eqLocusField (RingHom.id (Ω F))).map e.toRingHom := by
    rw [h]
    apply sup_le_sup
    · rintro _ ⟨a, rfl⟩
      exact ⟨algebraMap k (Kbar k L) a, rfl⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.mp hx
      refine Subfield.mem_map.mpr ⟨a, ?_, rfl⟩
      change σ a = a
      change a ∈ IntermediateField.fixedField
        (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F))) at ha
      rw [IntermediateField.mem_fixedField_iff] at ha
      exact ha σ hσH
  obtain ⟨τ, hτe, hτi⟩ := exists_extend_of_injective_tensor e i σ' hinj hL
  refine ⟨τ, MonoidHom.mem_ker.mpr ?_, ?_⟩
  · apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    change (res k L τ a : Ω L) = (a : Ω L)
    rw [res_apply_coe]
    exact hτi a
  · apply AlgEquiv.ext
    intro a
    exact e.injective ((hj τ a).trans (hτe a))

/-- If the image of a basis stays independent over the larger constants, the
tensor multiplication map into the common field is injective. -/
theorem tensor_lift_injective_of_basis {κ A C M ι : Type*}
    [Field κ] [Field A] [Field C] [Field M] [Algebra κ A] [Algebra κ C] [Algebra κ M]
    [Algebra C M] [IsScalarTower κ C M]
    (e : A →ₐ[κ] M) (b : Module.Basis ι κ A) (hind : LinearIndependent C (e ∘ b)) :
    Function.Injective
      (Algebra.TensorProduct.lift e (IsScalarTower.toAlgHom κ C M) (fun _ _ ↦ mul_comm _ _)) := by
  let i := IsScalarTower.toAlgHom κ C M
  change Function.Injective (Algebra.TensorProduct.lift e i (fun _ _ ↦ mul_comm _ _))
  let f : C ⊗[κ] A →ₐ[C] M :=
    Algebra.TensorProduct.lift (Algebra.ofId C M) e (fun _ _ ↦ mul_comm _ _)
  have he (j : ι) : f ((b.baseChange C) j) = e (b j) := by
    rw [Module.Basis.baseChange_apply]
    change i 1 * e (b j) = e (b j)
    rw [map_one, one_mul]
  have hf : Function.Injective f := by
    apply LinearMap.injective_of_linearIndependent (f := f.toLinearMap) (b.baseChange C).span_eq
    change LinearIndependent C (f ∘ b.baseChange C)
    rw [show (f ∘ b.baseChange C) = e ∘ b from funext he]
    exact hind
  let s := Algebra.TensorProduct.comm κ A C
  have hcomp (x : A ⊗[κ] C) :
      Algebra.TensorProduct.lift e i (fun _ _ ↦ mul_comm _ _) x = f (s x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a c =>
      change e a * i c = i c * e a
      exact mul_comm _ _
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [show (Algebra.TensorProduct.lift e i (fun _ _ ↦ mul_comm _ _) : A ⊗[κ] C → M) =
    f ∘ s from funext hcomp]
  exact hf.comp s.injective

/-- Geometric automorphisms of the pointed cover lift through the local constant
extension. Draft Corollary 9.4 (`cor:full`). -/
theorem geometric_restriction_surjective {K F k L : Type}
    [Field K] [Field F] [Algebra K F] [Field k] [Field L] [Algebra k L]
    (H : OpenSubgroup (Pi1 K F)) (e0 : Ω F →+* Ω L)
    (j : Gal(Ω L / L) →* Gal(Ω F / F)) (hj : ∀ σ x, e0 (j σ x) = σ (e0 x))
    (h : (algebraMap L (Ω L)).fieldRange = (algebraMap k (Ω L)).fieldRange ⊔
      (IntermediateField.fixedField
        (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).toSubfield.map e0)
    (hconst : ∀ x : Kbar K F, e0 x ∈ Kbar k L)
    (htr : Algebra.trdeg (Kbar K F) (Ω F) = 1)
    (hz : ∃ z, Transcendental (Kbar k L) (e0 z)) :
    ∀ σ ∈ (res K F).ker, (σ : Pi1 K F) ∈ H → ∃ τ ∈ (res k L).ker, j τ = σ := by
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let i : Kbar K F →+* Kbar k L :=
    (e0.comp (algebraMap (Kbar K F) (Ω F))).codRestrict (Kbar k L) hconst
  let : Algebra (Kbar K F) (Kbar k L) := i.toAlgebra
  let : Algebra (Kbar K F) (Ω L) := ((algebraMap (Kbar k L) (Ω L)).comp i).toAlgebra
  let : IsScalarTower (Kbar K F) (Kbar k L) (Ω L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let e : Ω F →ₐ[Kbar K F] Ω L := ⟨e0, fun _ ↦ rfl⟩
  let b := Module.Free.chooseBasis (Kbar K F) (Ω F)
  obtain ⟨z, hz⟩ := hz
  have hb : LinearIndependent (Kbar k L) (e ∘ b) :=
    linearIndependent_after_baseChange_of_trdeg_one i e0 rfl htr hz b.linearIndependent
  exact geometric_restriction_surjective_of_tensor_injective H e j hj h
    (tensor_lift_injective_of_basis e b hb)

end SectionConjecture
