import Mathlib.FieldTheory.Galois.Infinite
import SectionConjecture.Standard.CoverInvariants
import SectionConjecture.Standard.GenericCoverDegree
import SectionConjecture.PartI.LocalCoverCurve
import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.DiagonalCentre
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.LocalCovers
import SectionConjecture.PartI.GenericAbel

/-!
# The function field of the pullback of `[p^n]` by the Abel map

Draft §5, splitglobal.tex l.9–12: the covers `C_n` have geometric deck group `J_X[p^n]`. Over an
algebraically closed field `k` of constants, the pullback `X_k ×_{J,[p^n]} J`
(`LocalCover.cover`) is the cover of `X_k` whose function field is the fixed field of
`Δ_n = abelianLevel K F p n`, the maximal abelian extension of exponent `p^n` of `k(X)` that is
unramified everywhere.

* `constantCompositum k j`: the compositum `k · j(E)` in a field `T` containing `k`, for a
  `K`-embedding `j : E → T`;
* `baseChangeGenericPoint k j η`: for a generic point `η : Spec E → Y`, the generic point
  `Spec (k · j(E)) → Y_k`, through `k ⊗_K E → k · j(E)`;
* `geometricAbelianField K F k p n`: the fixed field of `Δ_n` in `Ω`, with the constants `k`;
* `exists_genericPoint_localCover`: a model of `X_k ×_{J,[p^n]} J` has a
  generic point `Spec (geometricAbelianField K F k p n) → C`, over the generic point of `X_k`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory SAV
open scoped TensorProduct

namespace SectionConjecture.Standard

section Compositum

variable {K E : Type} [Field K] [Field E] [Algebra K E] (k : Type) [Field k] [Algebra K k]
  {T : Type} [Field T] [Algebra K T] [Algebra k T] [IsScalarTower K k T]

/-- The compositum `k · j(E)` in `T`. -/
abbrev constantCompositum (j : E →ₐ[K] T) : IntermediateField k T :=
  IntermediateField.adjoin k (Set.range j)

/-- The multiplication map `k ⊗_K E → k · j(E)`. -/
def compositumTensorMap (j : E →ₐ[K] T) : k ⊗[K] E →ₐ[k] constantCompositum k j := by
  have : IsScalarTower K k (constantCompositum k j) := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply K k T a)
  let j' : E →ₐ[K] constantCompositum k j :=
    j.codRestrict ((constantCompositum k j).toSubalgebra.restrictScalars K) fun x ↦
      IntermediateField.subset_adjoin k _ ⟨x, rfl⟩
  exact Algebra.TensorProduct.lift (Algebra.ofId k _) j' fun _ _ ↦ mul_comm _ _

@[simp]
theorem compositumTensorMap_tmul (j : E →ₐ[K] T) (a : k) (x : E) :
    (compositumTensorMap k j (a ⊗ₜ[K] x) : T) = algebraMap k T a * j x :=
  rfl

/-- The generic point `Spec (k · j(E)) → Y_k` induced by `η : Spec E → Y`, through the
multiplication map `k ⊗_K E → k · j(E)`. -/
def baseChangeGenericPoint (j : E →ₐ[K] T) {Y : Over (Spec (.of K))} (η : spec K E ⟶ Y) :
    spec k (constantCompositum k j) ⟶ (baseChangeOver K k).obj Y :=
  Over.homMk (Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
    ConstantExtension.tensorToBaseChange η) (by
      rw [Category.assoc, ConstantExtension.tensorToBaseChange_over]
      change Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] E))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (constantCompositum k j)))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun a ↦ (compositumTensorMap k j).commutes a)

omit [Algebra K k] [IsScalarTower K k T] in
theorem constantCompositum_mono {E' : Type} [Field E'] [Algebra K E'] {i : E →ₐ[K] E'}
    {j : E' →ₐ[K] T} {j₀ : E →ₐ[K] T} (hj : ∀ x, j (i x) = j₀ x) :
    constantCompositum k j₀ ≤ constantCompositum k j := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact IntermediateField.subset_adjoin k _ ⟨i x, hj x⟩

/-- The base-changed generic point of a model of a curve function field is flat and a
monomorphism: `k · j(E)` is the fraction field of `k ⊗_K E`. -/
theorem baseChangeGenericPoint_flat_mono [CharZero K] [Algebra.IsAlgebraic K k]
    (hE : IsCurveFunctionField K E) (j : E →ₐ[K] T) {Y : Over (Spec (.of K))}
    (η : spec K E ⟶ Y) (hη : Flat η.left ∧ Mono η.left) :
    Flat (baseChangeGenericPoint k j η).left ∧ Mono (baseChangeGenericPoint k j η).left := by
  let B := constantCompositum k j
  let : Algebra (k ⊗[K] E) B := (compositumTensorMap k j).toAlgebra
  have : IsScalarTower k (k ⊗[K] E) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ ((compositumTensorMap k j).commutes a).symm
  have : IsFractionRing (k ⊗[K] E) B :=
    ConstantExtension.isFractionRing_tensor_of_adjoin hE j B rfl (compositumTensorMap k j)
      fun x ↦ (compositumTensorMap_tmul k j 1 x).trans (by rw [map_one, one_mul])
  exact ⟨ConstantExtension.tensorGenericPoint_flat (k := k) (L := B) η hη.1,
    ConstantExtension.tensorGenericPoint_mono (k := k) (L := B) η hη.2⟩

private theorem tensorToBaseChange_fst {A : Type} [CommRing A] [Algebra K A]
    {Y : Over (Spec (.of K))} (l : spec K A ⟶ Y) :
    ConstantExtension.tensorToBaseChange (k := k) l ≫
      Limits.pullback.fst Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K k))) =
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left := by
  simp only [ConstantExtension.tensorToBaseChange, Over.pullback_map_left, Category.assoc,
    Limits.pullback.lift_fst, SAV.spec, Over.mk_hom, Limits.pullbackSymmetry_hom_comp_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  rfl

private theorem tensorToBaseChange_comp {A B : Type} [CommRing A] [Algebra K A] [CommRing B]
    [Algebra K B] (f : A →ₐ[K] B) {Y : Over (Spec (.of K))} (l : spec K A ⟶ Y) :
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
        ConstantExtension.tensorToBaseChange l =
          ConstantExtension.tensorToBaseChange (k := k) (specMap f ≫ l) := by
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, tensorToBaseChange_fst, tensorToBaseChange_fst, Over.comp_left]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := A)).toRingHom) ≫ l.left =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K) (A := k) (B := B)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫ l.left
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  · change _ ≫ ((baseChangeOver K k).obj Y).hom =
      ConstantExtension.tensorToBaseChange (specMap f ≫ l) ≫ ((baseChangeOver K k).obj Y).hom
    rw [Category.assoc, ConstantExtension.tensorToBaseChange_over,
      ConstantExtension.tensorToBaseChange_over]
    change Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] A))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] B)))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun u : CommRingCat.of k ⟶ CommRingCat.of (k ⊗[K] B) ↦ Spec.map u)
      (CommRingCat.hom_ext (RingHom.ext fun c ↦
        (Algebra.TensorProduct.map (AlgHom.id k k) f).commutes c))

/-- The base-changed generic points are compatible with morphisms of models: if
`η ≫ g = Spec(i) ≫ η₀`, then the same holds after base change to `k`, with the inclusion
`k · j₀(E) ⊆ k · j(E')`. -/
theorem baseChangeGenericPoint_comp {E' : Type} [Field E'] [Algebra K E'] (i : E →ₐ[K] E')
    (j : E' →ₐ[K] T) (j₀ : E →ₐ[K] T) (hj : ∀ x, j (i x) = j₀ x) {Y Z : Over (Spec (.of K))}
    (η : spec K E' ⟶ Y) (g : Y ⟶ Z) (η₀ : spec K E ⟶ Z) (h : η ≫ g = specMap i ≫ η₀) :
    baseChangeGenericPoint k j η ≫ (baseChangeOver K k).map g =
      specMap (IntermediateField.inclusion (constantCompositum_mono k hj)) ≫
        baseChangeGenericPoint k j₀ η₀ := by
  have hring : (compositumTensorMap k j).toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k k) i).toRingHom =
      (IntermediateField.inclusion (constantCompositum_mono k hj)).toRingHom.comp
        (compositumTensorMap k j₀).toRingHom := by
    refine RingHom.ext fun z ↦ ?_
    induction z with
    | tmul a x =>
      apply Subtype.ext
      simp [hj]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext1
  change (Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
      ConstantExtension.tensorToBaseChange η) ≫ ((baseChangeOver K k).map g).left =
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion
      (constantCompositum_mono k hj)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (compositumTensorMap k j₀).toRingHom) ≫
        ConstantExtension.tensorToBaseChange η₀
  have hnat : ConstantExtension.tensorToBaseChange (k := k) η ≫ ((baseChangeOver K k).map g).left =
      ConstantExtension.tensorToBaseChange (k := k) (η ≫ g) := by
    simp only [ConstantExtension.tensorToBaseChange, Category.assoc, ← Over.comp_left,
      ← Functor.map_comp]
  rw [Category.assoc, hnat, h, ← tensorToBaseChange_comp, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    hring]

end Compositum

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- The fixed field in `Ω` of `Δ_n = abelianLevel K F p n`, as a field over the constants `k`:
the maximal abelian extension of exponent `p^n` of `k(X)` unramified at every place. -/
abbrev geometricAbelianField (k : Type) [Field k] [Algebra k (Ω F)] (p n : ℕ) :
    IntermediateField k (Ω F) :=
  IntermediateField.adjoin k (IntermediateField.fixedField
    ((abelianLevel K F p n).comap (QuotientGroup.mk' (inertiaKernel K F))) : Set (Ω F))

variable {K F}

/-- `k(X) ⊆ geometricAbelianField K F k p n`. -/
theorem constantCompositum_le_geometricAbelianField (k : Type) [Field k] [Algebra K k]
    [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (p n : ℕ) :
    constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ geometricAbelianField K F k p n := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro _ ⟨x, rfl⟩
  refine IntermediateField.subset_adjoin k _ ?_
  exact (IntermediateField.fixedField _).algebraMap_mem x

section Degree

open IntermediateField

/-- Every embedding of an algebraic closure of the constant field into `Ω` has image
equal to the algebraic constants in `Ω`. -/
private theorem mem_constantRange_iff (k : Type) [Field k] [IsAlgClosed k]
    [Algebra K k] [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)]
    (x : Ω F) :
    x ∈ Set.range (algebraMap k (Ω F)) ↔ x ∈ Kbar K F := by
  constructor
  · rintro ⟨c, rfl⟩
    exact mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic c).algebraMap
  · intro hx
    have hxk : IsIntegral k x := ((mem_algebraicClosure_iff.mp hx).tower_top k).isIntegral
    exact (IsAlgClosed.splits (minpoly k x)).mem_range_of_isRoot (minpoly.ne_zero hxk)
      (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval k x)

private theorem finrank_geometricAbelianField_eq_relIndex [CharZero K]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (p n : ℕ)
    (h : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤
      geometricAbelianField K F k p n) :
    let E := constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))
    let M := geometricAbelianField K F k p n
    letI : Algebra E M := (inclusion h).toAlgebra
    Module.finrank E M = (abelianLevel K F p n).relIndex (pi1Res K F).ker := by
  let E := constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))
  let M := geometricAbelianField K F k p n
  let : Algebra E M := (inclusion h).toAlgebra
  change Module.finrank E M = _
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let f : F →+* E := (algebraMap F (Ω F)).codRestrict E.toSubring fun x ↦
    subset_adjoin k _ ⟨x, rfl⟩
  let : Algebra F E := f.toAlgebra
  have : IsScalarTower F E (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : CharZero E := charZero_of_injective_algebraMap f.injective
  have : Module.IsTorsionFree E (Ω F) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E (Ω F)).injective
  have : IsAlgClosure E (Ω F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) E⟩
  have : IsGalois E (Ω F) := IsAlgClosure.isGalois E (Ω F)
  let r : Gal(Ω F / E) →* Gal(Ω F / F) :=
    { toFun := AlgEquiv.restrictScalars F
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hr : r.range = (res K F).ker := by
    ext σ
    change (∃ τ, r τ = σ) ↔ res K F σ = 1
    constructor
    · rintro ⟨τ, rfl⟩
      apply AlgEquiv.ext
      intro c
      obtain ⟨a, ha⟩ := (mem_constantRange_iff k (c : Ω F)).mpr c.property
      apply Subtype.ext
      change ((res K F (r τ)) c : Ω F) = c
      rw [res_apply_coe, ← ha]
      exact τ.commutes (algebraMap k E a)
    · intro hσ
      have hfix : E.toSubfield ≤ σ.toRingHom.eqLocusField (RingHom.id _) := by
        change (IntermediateField.adjoin k
          (Set.range (IsScalarTower.toAlgHom K F (Ω F)))).toSubfield ≤ _
        rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
        rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
        · let c : Kbar K F :=
            ⟨algebraMap k (Ω F) a, (mem_constantRange_iff k _).mp ⟨a, rfl⟩⟩
          change σ (c : Ω F) = c
          rw [← res_apply_coe, hσ]
          rfl
        · exact σ.commutes b
      let τ : Gal(Ω F / E) :=
        { σ.toRingEquiv with commutes' := fun a ↦ hfix a.property }
      exact ⟨τ, AlgEquiv.ext fun _ ↦ rfl⟩
  let q := QuotientGroup.mk' (inertiaKernel K F)
  let H := (abelianLevel K F p n).comap q
  let L := fixedField H
  have hH : H ≤ (res K F).ker := fun σ hσ ↦ abelianLevel_le_ker p n hσ
  have hM : (M : Set (Ω F)) = (L : Set (Ω F)) := by
    apply Set.Subset.antisymm
    · have hL : (algebraMap k (Ω F)).fieldRange ≤ L.toSubfield := by
        rintro _ ⟨a, rfl⟩
        let c : Kbar K F :=
          ⟨algebraMap k (Ω F) a, (mem_constantRange_iff k _).mp ⟨a, rfl⟩⟩
        change (c : Ω F) ∈ fixedField H
        refine (mem_fixedField_iff H _).mpr fun σ hσ ↦ ?_
        rw [← res_apply_coe, show res K F σ = 1 from hH hσ]
        rfl
      let L' : IntermediateField k (Ω F) := L.toSubfield.toIntermediateField
        fun a ↦ hL ⟨a, rfl⟩
      exact show M ≤ L' from adjoin_le_iff.mpr (fun _ hx ↦ hx)
    · exact subset_adjoin k _
  have hHcl : IsClosed (H : Set Gal(Ω F / F)) :=
    (Subgroup.isClosed_topologicalClosure _).preimage QuotientGroup.continuous_mk
  have hLfix : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHcl⟩
  let N := IntermediateField.extendScalars h
  have hNfix : N.fixingSubgroup = H.comap r := by
    ext τ
    rw [Subgroup.mem_comap, ← hLfix, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    change (∀ x ∈ M, τ x = x) ↔ ∀ x ∈ L, τ x = x
    exact forall_congr' fun x ↦ imp_congr (Set.ext_iff.mp hM x) Iff.rfl
  have hq : (res K F).ker.map q = (pi1Res K F).ker := by
    change (((pi1Res K F).ker.comap q).map q) = _
    exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
  calc
    Module.finrank E M = Module.finrank E N := rfl
    _ = N.fixingSubgroup.index := IntermediateField.finrank_eq_fixingSubgroup_index (Ω F) N
    _ = H.relIndex r.range := by rw [hNfix, Subgroup.index_comap]
    _ = (abelianLevel K F p n).relIndex (pi1Res K F).ker := by
      rw [hr, Subgroup.relIndex_comap, hq]

/-- The function field fixed by the geometric subgroup at level `p^n` has degree
`p^(2gn)` over the compositum of the function field and the algebraic constants
(draft §5, splitglobal.tex l.9–12). -/
theorem finrank_geometricAbelianField [CharZero K] (hF : IsCurveFunctionField K F)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra K k] [Algebra.IsAlgebraic K k]
    [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (p : ℕ) [Fact p.Prime] (n : ℕ)
    (h : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤
      geometricAbelianField K F k p n) :
    let E := constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))
    let M := geometricAbelianField K F k p n
    letI : Algebra E M := (inclusion h).toAlgebra
    FiniteDimensional E M ∧ Module.finrank E M = p ^ (2 * genus K F * n) := by
  let E := constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))
  let M := geometricAbelianField K F k p n
  let : Algebra E M := (inclusion h).toAlgebra
  have hdeg : Module.finrank E M = p ^ (2 * genus K F * n) :=
    (finrank_geometricAbelianField_eq_relIndex k p n h).trans (relIndex_abelianLevel hF p n)
  refine ⟨FiniteDimensional.of_finrank_pos ?_, hdeg⟩
  rw [hdeg]
  exact pow_pos (Fact.out : p.Prime).pos _

end Degree

section CoverPoint

open Limits

/-- The function field of a model of the local cover embeds in the ambient algebraic closure
over the constant compositum. The resulting generic point is flat and monic and lies over
the base-changed generic point of the original curve. -/
theorem exists_genericPoint_embedded_localCover {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (x₀ : X.Point k)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ (p ^ n)) :
    ∃ (N : IntermediateField k (Ω F))
      (hN : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ N)
      (ηP : spec k N ⟶ P.toOver), Flat ηP.left ∧ Mono ηP.left ∧
        ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
          specMap (IntermediateField.inclusion hN) ≫
            baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  let j := IsScalarTower.toAlgHom K F (Ω F)
  let b := baseChangeGenericPoint k j ηX
  have hb : Flat b.left ∧ Mono b.left := baseChangeGenericPoint_flat_mono k hF j ηX hηX
  have : Flat b.left := hb.1
  have : Mono b.left := hb.2
  have : IsIntegral P.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton P.toOver.hom
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  let c := LocalCover.toCurve 𝒥 x₀ (p ^ n)
  have : IsFinite c.left := LocalCover.isFinite_toCurve 𝒥 x₀ hp
  have : Etale c.left := LocalCover.etale_toCurve 𝒥 x₀ hp
  have : Surjective c.left := LocalCover.surjective_toCurve 𝒥 x₀ hp
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have : IsFinite (e.hom ≫ c).left := inferInstanceAs (IsFinite (e.hom.left ≫ c.left))
  have : Etale (e.hom ≫ c).left := inferInstanceAs (Etale (e.hom.left ≫ c.left))
  have : Surjective (e.hom ≫ c).left := inferInstanceAs (Surjective (e.hom.left ≫ c.left))
  exact exists_genericPoint_of_finiteEtale (constantCompositum k j) b (e.hom ≫ c)

end CoverPoint

section Invariance

open scoped commutatorElement

variable [CharZero K]

private abbrev galK (σ : Gal(Ω F / F)) : Ω F →ₐ[K] Ω F :=
  σ.toAlgHom.restrictScalars K

/-- A division point of a geometric invariant point is fixed by the geometric subgroup
generated by inertia, commutators and powers of the division level. -/
theorem fixed_division_of_mem_abelianLevel (J : SAV.AbVar K) (p n : ℕ) (hp : 0 < p)
    (b : J.Point (Ω F))
    (hfix : ∀ σ ∈ (res K F).ker,
      J.map (σ.toAlgHom.restrictScalars K) ((p ^ n) • b) = (p ^ n) • b)
    (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ abelianLevel K F p n) :
    J.map (σ.toAlgHom.restrictScalars K) b = b := by
  let D := (res K F).ker
  let π := QuotientGroup.mk' (inertiaKernel K F)
  have hact (s t : Gal(Ω F / F)) (x : J.Point (Ω F)) :
      J.map (galK (s * t)) x = J.map (galK s) (J.map (galK t) x) :=
    J.map_comp (galK s) (galK t) x
  let S : Subgroup Gal(Ω F / F) :=
    { carrier := {τ | J.map (galK τ) b = b}
      one_mem' := J.map_id b
      mul_mem' := fun {s t} hs ht => by
        change J.map (galK (s * t)) b = b
        rw [hact, show J.map (galK t) b = b from ht]
        exact hs
      inv_mem' := fun {s} hs => by
        change J.map (galK s⁻¹) b = b
        rw [← show J.map (galK s) b = b from hs] at ⊢
        calc
          J.map (galK s⁻¹) (J.map (galK s) b) = b := by
            rw [← hact, inv_mul_cancel]
            exact J.map_id b
          _ = J.map (galK s) b := hs.symm }
  have htor (s : D) : (p ^ n) • (J.map (galK s.val) b - b) = 0 := by
    rw [smul_sub, ← map_nsmul, hfix _ s.2, sub_self]
  have hfixed (s t : D) :
      J.map (galK s.val) (J.map (galK t.val) b - b) = J.map (galK t.val) b - b := by
    let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
    obtain ⟨y, _, hy⟩ := SAV.PowAPI.desc J (pow_pos hp n) (Kbar K F).val _ (htor t)
    have he : (galK s.val).comp (Kbar K F).val = (Kbar K F).val := by
      apply AlgHom.ext
      intro x
      change s.val x = (x : Ω F)
      rw [← res_apply_coe K F, MonoidHom.mem_ker.mp s.2]
      rfl
    rw [← hy, ← J.map_comp, he]
  let d : D →* Multiplicative (J.Point (Ω F)) :=
    { toFun := fun s => Multiplicative.ofAdd (J.map (galK s.val) b - b)
      map_one' := by
        change Multiplicative.ofAdd (J.map (AlgHom.id K _) b - b) = _
        rw [J.map_id, sub_self]
        rfl
      map_mul' := fun s t => by
        change Multiplicative.ofAdd (J.map (galK (s.val * t.val)) b - b) =
          Multiplicative.ofAdd ((J.map (galK s.val) b - b) + (J.map (galK t.val) b - b))
        congr 1
        rw [hact]
        calc
          _ = (J.map (galK s.val) (J.map (galK t.val) b) - J.map (galK s.val) b) +
              (J.map (galK s.val) b - b) := (sub_add_sub_cancel _ _ _).symm
          _ = _ := by rw [← map_sub, hfixed, add_comm] }
  have hker (s : D) (hs : d s = 1) : s.val ∈ S := sub_eq_zero.mp hs
  have hS : (S.map π).comap π = S := by
    apply Subgroup.comap_map_eq_self
    rw [QuotientGroup.ker_mk']
    exact fun τ hτ => PointKummer.fixed_division_of_fixed_inertiaKernel J (pow_pos hp n) b
      (fun t ht => hfix t (inertiaKernel_le_ker_res ht)) τ hτ
  have hclosed : IsClosed (S.map π : Set (Pi1 K F)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).isClosed_preimage]
    change IsClosed (↑((S.map π).comap π) : Set Gal(Ω F / F))
    rw [hS]
    exact PointKummer.isClosed_pointStabilizer J b
  have hle : abelianLevel K F p n ≤ S.map π := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hclosed
    · refine Subgroup.commutator_le.mpr ?_
      intro a ha b hb
      obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) a
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) b
      let s' : D := ⟨s, ha⟩
      let t' : D := ⟨t, hb⟩
      refine ⟨⁅s, t⁆, hker ⁅s', t'⁆ ?_, map_commutatorElement π s t⟩
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    · refine (Subgroup.closure_le _).mpr fun a ha => ?_
      obtain ⟨_, ⟨y, hy, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
      obtain ⟨c, rfl⟩ := isConj_iff.mp hc
      let z := c * y * c⁻¹
      have hz : z ∈ (pi1Res K F).ker := (pi1Res K F).normal_ker.conj_mem y hy c
      obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (inertiaKernel K F) z
      let t' : D := ⟨t, by
        change pi1Res K F (QuotientGroup.mk' (inertiaKernel K F) t) = 1
        rw [ht]
        exact hz⟩
      refine ⟨t ^ p ^ n, hker (t' ^ p ^ n) ?_, ?_⟩
      · rw [map_pow]
        exact htor t'
      · rw [map_pow, ht, conj_pow]
  change σ ∈ S
  rw [← hS]
  exact hle hσ

open AlgebraicGeometry CategoryTheory SAV TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

section Cover

variable {k : Type} [Field k] [Algebra K k] [Algebra.IsAlgebraic K k]
  [Algebra k (Ω F)] [IsScalarTower K k (Ω F)]

private def galOver (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) : Ω F →ₐ[k] Ω F :=
  ⟨σ.toRingHom, fun a => by
    have ha : algebraMap k (Ω F) a ∈ Kbar K F :=
      mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic a).algHom
        (IsScalarTower.toAlgHom K k (Ω F)))
    let b : Kbar K F := ⟨_, ha⟩
    change σ b = (b : Ω F)
    rw [← res_apply_coe K F, MonoidHom.mem_ker.mp hσ]
    rfl⟩

omit [CharZero K] in
private theorem galOver_comp_compositum (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
    (galOver (k := k) σ hσ).comp (constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))).val =
      (constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))).val := by
  let L : IntermediateField k (Ω F) :=
    ((galOver (k := k) σ hσ).toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      (galOver (k := k) σ hσ).commutes
  have hL : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ L := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact σ.commutes x
  exact AlgHom.ext fun x => hL x.2

private def specTowerIso : spec K (Ω F) ≅
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K k)))).obj (spec k (Ω F)) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((spec k (Ω F)).hom ≫ (spec K k).hom) = (spec K (Ω F)).hom
    rw [Category.id_comp]
    exact (specMap (IsScalarTower.toAlgHom K k (Ω F))).w)

private def jacReadout {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (u : spec k (Ω F) ⟶ (LocalCover.jac 𝒥 k).toOver) : (ofTC 𝒥.J).Point (Ω F) :=
  Additive.ofMul ((specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 u)

omit [CharZero K] [Algebra.IsAlgebraic K k] in
private theorem jacReadout_injective {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) :
    Function.Injective (jacReadout (k := k) (F := F) 𝒥) := by
  intro u v h
  apply ((Over.mapPullbackAdj (spec K k).hom).homEquiv (spec k (Ω F)) 𝒥.J.toOver).symm.injective
  change LocalCover.toJacOver 𝒥 u = LocalCover.toJacOver 𝒥 v
  exact (cancel_epi (specTowerIso (k := k) (F := F)).hom).mp (congrArg Additive.toMul h)

omit [CharZero K] [Algebra.IsAlgebraic K k] in
private theorem jacReadout_pow {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (u : spec k (Ω F) ⟶ (LocalCover.jac 𝒥 k).toOver) (m : ℕ) :
    m • jacReadout 𝒥 u = jacReadout 𝒥 (u ^ m) := by
  change ((specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 u) ^ m =
    (specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 (u ^ m)
  rw [← MonObj.comp_pow, ← LocalCover.toJacOver_pow]

omit [CharZero K] in
private theorem jacReadout_galOver {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (u : spec k (Ω F) ⟶ (LocalCover.jac 𝒥 k).toOver)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
    jacReadout 𝒥 (specMap (galOver σ hσ) ≫ u) =
      (ofTC 𝒥.J).map (galK σ) (jacReadout 𝒥 u) := by
  change (specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 (specMap (galOver σ hσ) ≫ u) =
    specMap (galK σ) ≫ (specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 u
  rw [LocalCover.toJacOver_comp, ← Category.assoc, ← Category.assoc]
  congr 1

omit [CharZero K] [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] in
private def specTowerIsoOf (L : Type) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower K k L] :
    spec K L ≅ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K k)))).obj (spec k L) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ ((spec k L).hom ≫ (spec K k).hom) = (spec K L).hom
    rw [Category.id_comp]
    exact (specMap (IsScalarTower.toAlgHom K k L)).w)

omit [CharZero K] [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] in
/-- The `J`-coordinate of a point of `J_k` over a field `L` over `k`, as a point of `J` over `L`;
`jacReadout` for `L = Ω`. -/
private def jacReadoutOf {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {L : Type} [Field L]
    [Algebra K L] [Algebra k L] [IsScalarTower K k L]
    (u : spec k L ⟶ (LocalCover.jac 𝒥 k).toOver) : (ofTC 𝒥.J).Point L :=
  Additive.ofMul ((specTowerIsoOf (k := k) L).hom ≫ LocalCover.toJacOver 𝒥 u)

omit [CharZero K] [Algebra.IsAlgebraic K k] in
private theorem map_jacReadoutOf {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) {L : Type}
    [Field L] [Algebra K L] [Algebra k L] [IsScalarTower K k L] (g : L →ₐ[k] Ω F)
    (u : spec k L ⟶ (LocalCover.jac 𝒥 k).toOver) :
    (ofTC 𝒥.J).map (g.restrictScalars K) (jacReadoutOf 𝒥 u) = jacReadout 𝒥 (specMap g ≫ u) := by
  change specMap (g.restrictScalars K) ≫ (specTowerIsoOf (k := k) L).hom ≫
      LocalCover.toJacOver 𝒥 u =
    (specTowerIso (k := k)).hom ≫ LocalCover.toJacOver 𝒥 (specMap g ≫ u)
  rw [LocalCover.toJacOver_comp, ← Category.assoc, ← Category.assoc]
  congr 1

omit [CharZero K] [Algebra.IsAlgebraic K k] in
/-- The coordinate in `X_k` of the generic point of the Abel pullback, over `Ω`. -/
private theorem genericPoint_toCurve (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver)
    (𝒥 : X.AbelJacobiSystem) (x₀ : X.Point k) (N' : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ N') {N : IntermediateField k (Ω F)}
    (hN : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ N)
    (ηP : spec k N ⟶ P.toOver)
    (hproj : ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ N' =
      specMap (IntermediateField.inclusion hN) ≫
        baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX) :
    (specMap N.val ≫ ηP ≫ e.hom) ≫ LocalCover.toCurve 𝒥 x₀ N' =
      specMap (constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))).val ≫
        baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX := by
  rw [Category.assoc, Category.assoc, hproj, ← Category.assoc, ← specMap_comp]
  rfl

omit [CharZero K] [Algebra.IsAlgebraic K k] in
/-- The `J`-coordinate of the Abel–Jacobi image of the base-changed generic point is the
Abel–Jacobi value at the generic point. -/
private theorem jacReadout_abelJacobi (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver)
    (𝒥 : X.AbelJacobiSystem) (z : X.Point k) :
    jacReadout 𝒥 ((specMap (constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))).val ≫
        baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX) ≫ 𝒥.abelJacobi k z) =
      abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k z) (IsScalarTower.toAlgHom K k (Ω F))
        (specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ ηX) := by
  let j := IsScalarTower.toAlgHom K F (Ω F)
  have hw : (specMap (constantCompositum k j).val ≫ baseChangeGenericPoint k j ηX).left =
      baseChangePoint (IsScalarTower.toAlgHom K k (Ω F)) (specMap j ≫ ηX) := by
    apply Limits.pullback.hom_ext
    · rw [baseChangePoint, Limits.pullback.lift_fst]
      change (Spec.map (CommRingCat.ofHom (constantCompositum k j).val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
            ConstantExtension.tensorToBaseChange ηX) ≫ _ =
        Spec.map (CommRingCat.ofHom j.toRingHom) ≫ ηX.left
      rw [Category.assoc, Category.assoc, tensorToBaseChange_fst, ← Spec.map_comp_assoc,
        ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext x
      simp [j]
    · rw [baseChangePoint, Limits.pullback.lift_snd]
      change (Spec.map (CommRingCat.ofHom (constantCompositum k j).val.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (compositumTensorMap k j).toRingHom) ≫
            ConstantExtension.tensorToBaseChange ηX) ≫ ((baseChangeOver K k).obj X.toOver).hom =
        Spec.map (CommRingCat.ofHom (algebraMap k (Ω F)))
      rw [Category.assoc, Category.assoc, ConstantExtension.tensorToBaseChange_over]
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] F))) = _
      rw [← Spec.map_comp_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← CommRingCat.ofHom_comp]
      congr 2
      ext a
      change ((compositumTensorMap k j) (algebraMap k (k ⊗[K] F) a) : Ω F) = _
      rw [AlgHom.commutes]
      rfl
  apply congrArg Additive.ofMul
  ext1
  rw [LocalCover.toJacOver_comp, LocalCover.toJacOver_eq]
  change 𝟙 _ ≫ (specMap (constantCompositum k j).val ≫ baseChangeGenericPoint k j ηX).left ≫
    (𝒥.abelJacobi k z).left ≫ Limits.pullback.fst _ _ = _
  rw [Category.id_comp, hw]
  rfl

omit [CharZero K] in
/-- An automorphism of `Ω` over `k · F` that fixes the `J`-coordinate of the generic point of the
Abel pullback fixes its function field: it fixes both coordinates of the generic point
(`LocalCover.hom_ext`), which is a monomorphism. -/
private theorem fixed_of_fixed_jacReadout (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver)
    (𝒥 : X.AbelJacobiSystem) (x₀ : X.Point k) (N' : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ N') {N : IntermediateField k (Ω F)}
    (hN : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ N)
    (ηP : spec k N ⟶ P.toOver) (hmono : Mono ηP.left)
    (hproj : ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ N' =
      specMap (IntermediateField.inclusion hN) ≫
        baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX)
    (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker)
    (hfix : (ofTC 𝒥.J).map (galK σ)
        (jacReadout 𝒥 ((specMap N.val ≫ ηP ≫ e.hom) ≫ LocalCover.toJac 𝒥 x₀ N')) =
      jacReadout 𝒥 ((specMap N.val ≫ ηP ≫ e.hom) ≫ LocalCover.toJac 𝒥 x₀ N')) :
    ∀ a ∈ N, σ a = a := by
  let x := specMap N.val ≫ ηP ≫ e.hom
  have hbase : (specMap (galOver σ hσ) ≫ x) ≫ LocalCover.toCurve 𝒥 x₀ N' =
      x ≫ LocalCover.toCurve 𝒥 x₀ N' := by
    rw [Category.assoc, genericPoint_toCurve X ηX 𝒥 x₀ N' P e hN ηP hproj, ← Category.assoc,
      ← specMap_comp, galOver_comp_compositum]
  have hu : specMap (galOver σ hσ) ≫ x ≫ LocalCover.toJac 𝒥 x₀ N' =
      x ≫ LocalCover.toJac 𝒥 x₀ N' :=
    jacReadout_injective 𝒥 ((jacReadout_galOver 𝒥 _ σ hσ).trans hfix)
  have hx : specMap (galOver σ hσ) ≫ x = x :=
    LocalCover.hom_ext 𝒥 x₀ hbase (by rwa [Category.assoc])
  have hmaps : (galOver σ hσ).comp N.val = N.val := by
    let : Mono ηP := ⟨fun g h H => Over.OverMorphism.ext
      ((cancel_mono ηP.left).mp (congrArg Over.Hom.left H))⟩
    apply SAV.specMap_injective
    rw [specMap_comp]
    apply (cancel_mono ηP).mp
    apply (cancel_mono e.hom).mp
    simpa only [Category.assoc, x] using hx
  intro a ha
  exact DFunLike.congr_fun hmaps ⟨a, ha⟩

/-- The function field of the Abel pullback at level `p^n`, embedded over the geometric
base function field, lies in the extension cut out by `abelianLevel`. -/
theorem le_geometricAbelianField_of_genericPoint
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (𝒥 : X.AbelJacobiSystem)
    (x₀ : X.Point k) (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ (p ^ n))
    {N : IntermediateField k (Ω F)}
    (hN : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ N)
    (ηP : spec k N ⟶ P.toOver) (hmono : Mono ηP.left)
    (hproj : ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
      specMap (IntermediateField.inclusion hN) ≫
        baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX) :
    N ≤ geometricAbelianField K F k p n := by
  let E := constantCompositum k (IsScalarTower.toAlgHom K F (Ω F))
  let x := specMap N.val ≫ ηP ≫ e.hom
  let u := x ≫ LocalCover.toJac 𝒥 x₀ (p ^ n)
  have hxproj : x ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
      specMap E.val ≫ baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX :=
    genericPoint_toCurve X ηX 𝒥 x₀ (p ^ n) P e hN ηP hproj
  have hbase (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
      (specMap (galOver σ hσ) ≫ x) ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
        x ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) := by
    rw [Category.assoc, hxproj, ← Category.assoc, ← specMap_comp, galOver_comp_compositum]
  have hmul (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
      specMap (galOver σ hσ) ≫ u ^ (p ^ n) = u ^ (p ^ n) := by
    have h : u ^ (p ^ n) =
        (x ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n)) ≫ LocalCover.abelEmbedding 𝒥 x₀ := by
      change (x ≫ LocalCover.toJac 𝒥 x₀ (p ^ n)) ^ (p ^ n) = _
      rw [← LocalCover.comp_mulMap k 𝒥, Category.assoc, ← LocalCover.toCurve_abelEmbedding,
        ← Category.assoc]
    rw [h, ← Category.assoc, ← Category.assoc, hbase σ hσ]
  have hfix (σ : Gal(Ω F / F)) (hσ : σ ∈ (res K F).ker) :
      (ofTC 𝒥.J).map (galK σ) ((p ^ n) • jacReadout 𝒥 u) = (p ^ n) • jacReadout 𝒥 u := by
    rw [jacReadout_pow, ← jacReadout_galOver 𝒥 _ σ hσ, hmul σ hσ]
  intro a ha
  apply IntermediateField.subset_adjoin k
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hσ
  exact fixed_of_fixed_jacReadout X ηX 𝒥 x₀ (p ^ n) P e hN ηP hmono hproj σ
    (abelianLevel_le_ker p n hσ) (fixed_division_of_mem_abelianLevel (ofTC 𝒥.J) p n
      (Fact.out : p.Prime).pos (jacReadout 𝒥 u) hfix σ hσ) a ha

end Cover

end Invariance

section Comparison

open IntermediateField

private theorem eq_of_degree_lower_bound {k T : Type} [Field k] [Field T]
    [Algebra k T] {E M N : IntermediateField k T}
    (hN : E ≤ N) (hM : E ≤ M) (h : N ≤ M)
    (d : ℕ) (hdeg : letI : Algebra E M := (inclusion hM).toAlgebra
                  FiniteDimensional E M ∧ Module.finrank E M = d)
    (hlower : letI : Algebra E N := (inclusion hN).toAlgebra
              FiniteDimensional E N → d ≤ Module.finrank E N) : N = M := by
  let : Algebra E N := (inclusion hN).toAlgebra
  let : Algebra E M := (inclusion hM).toAlgebra
  obtain ⟨hfin, hd⟩ := hdeg
  let i : N →ₐ[E] M := { (inclusion h).toRingHom with commutes' := fun _ ↦ rfl }
  have hi : Function.Injective i.toLinearMap := i.injective
  have hn := FiniteDimensional.of_injective i.toLinearMap hi
  have heq : Module.finrank E N = Module.finrank E M :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hd.trans_le (hlower hn))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  refine le_antisymm h fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  have he : (y : T) = x := congrArg Subtype.val hy
  exact he ▸ y.property

private theorem eq_geometricAbelianField_of_le [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (x₀ : X.Point k)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ (p ^ n))
    {N : IntermediateField k (Ω F)}
    (hN : constantCompositum k (IsScalarTower.toAlgHom K F (Ω F)) ≤ N)
    (ηP : spec k N ⟶ P.toOver) (hηP : Flat ηP.left ∧ Mono ηP.left)
    (hproj : ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
      specMap (inclusion hN) ≫ baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX)
    (hle : N ≤ geometricAbelianField K F k p n) :
    N = geometricAbelianField K F k p n := by
  let j := IsScalarTower.toAlgHom K F (Ω F)
  let E := constantCompositum k j
  have hM := constantCompositum_le_geometricAbelianField (K := K) (F := F) k p n
  apply eq_of_degree_lower_bound hN hM hle _ (finrank_geometricAbelianField hF k p n hM)
  let : Algebra E N := (inclusion hN).toAlgebra
  have : IsScalarTower k E N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro hfin
  have hm := (baseChangeGenericPoint_flat_mono k hF j ηX hηX).2
  have hc : Nat.card (TauCeti.TateModuleLevel p ((ofTC 𝒥.J).Point k) n) ≤ Module.finrank E N :=
    card_torsion_le_cover_degree 𝒥 x₀ (p ^ n) P e (baseChangeGenericPoint k j ηX)
      hm ηP hηP hproj
  rw [card_tateModuleLevel_eq, dimNat_jacobian_eq_genus hF X ηX hηX 𝒥, ← pow_mul,
    mul_comm n] at hc
  exact hc

end Comparison

/-- The function field of the Abel pullback over the algebraic closure of the constants
is the field fixed by the abelian level subgroup (draft §5, splitglobal.tex l.9–12).
The generic lift lies in this field because inertia, commutators and `p^n`-th powers
fix its Jacobian coordinate. The translations by `J[p^n]` then account for the full
degree of the fixed field. -/
theorem exists_genericPoint_localCover [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)] (x₀ : X.Point k)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 x₀ (p ^ n)) :
    ∃ ηP : spec k (geometricAbelianField K F k p n) ⟶ P.toOver, Flat ηP.left ∧ Mono ηP.left ∧
      ηP ≫ e.hom ≫ LocalCover.toCurve 𝒥 x₀ (p ^ n) =
        specMap (IntermediateField.inclusion
          (constantCompositum_le_geometricAbelianField k p n)) ≫
          baseChangeGenericPoint k (IsScalarTower.toAlgHom K F (Ω F)) ηX := by
  obtain ⟨N, hN, u, hu, hm, hπ⟩ :=
    exists_genericPoint_embedded_localCover hF X ηX hηX 𝒥 k x₀ p n P e
  have hle := le_geometricAbelianField_of_genericPoint X ηX 𝒥 x₀ p n P e hN u hm hπ
  have he := eq_geometricAbelianField_of_le hF X ηX hηX 𝒥 k x₀ p n P e hN u ⟨hu, hm⟩ hπ hle
  subst N
  exact ⟨u, hu, hm, hπ⟩

open scoped CategoryTheory.MonObj in
/-- **Kummer theory of the Abel pullback over the constants** (draft §5, splitglobal.tex l.9–12;
layerfinite.tex l.41–44: "the geometric covers are pullbacks of multiplication by `p^n` by the Abel
maps"). Let `M = geometricAbelianField K F k p n`, the function field inside `Ω` of the pullback
`C` of `[p^n]` by the Abel map `X_k → J_k` at `x₀` (`exists_genericPoint_localCover`). Some
`Ψ ∈ J(M)` is a `p^n`-th root of the value `AJ_{x₀}(η)` of that Abel map at the generic point `η`
of `X`, and an automorphism of `Ω` over `k · F` that fixes `Ψ` fixes `M` pointwise. Together:
`M = k · F(Ψ)`.

Proof: let `ηP` be the generic point of `C` from `exists_genericPoint_localCover`, and `Ψ` its
coordinate in `J` (`LocalCover.toJac`). The defining square of `C`
(`LocalCover.toCurve_abelEmbedding`) gives `p^n Ψ = AJ_{x₀}(η)`, as the coordinate of `ηP` in
`X_k` is the base change of `η`. If `σ` fixes `Ψ`, it fixes both coordinates of `ηP`, since it
fixes `k · F` and hence the coordinate in `X_k`, so it fixes `ηP` (`LocalCover.hom_ext`); as `ηP`
is a monomorphism, `σ` is the identity on `M`. That second half is shared with the proof of
`le_geometricAbelianField_of_genericPoint`. -/
theorem exists_root_abelValue_geometricAbelianField [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : spec K F ⟶ X.toOver) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (𝒥 : X.AbelJacobiSystem) (k : Type) [Field k] [IsAlgClosed k] [Algebra K k]
    [Algebra.IsAlgebraic K k] [Algebra k (Ω F)] [IsScalarTower K k (Ω F)]
    (x₀ : spec K k ⟶ X.toOver) (p : ℕ) [Fact p.Prime] (n : ℕ) (P : SmoothProjCurve k)
    (e : P.toOver ≅ LocalCover.cover 𝒥 (X.rationalPointOfSpec x₀) (p ^ n)) :
    ∃ Ψ : (ofTC 𝒥.J).Point (geometricAbelianField K F k p n),
      p ^ n • (ofTC 𝒥.J).map ((geometricAbelianField K F k p n).val.restrictScalars K) Ψ =
        abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec x₀))
          (IsScalarTower.toAlgHom K k (Ω F)) (specMap (IsScalarTower.toAlgHom K F (Ω F)) ≫ ηX) ∧
      ∀ σ : Gal(Ω F / F), σ ∈ (res K F).ker →
        (ofTC 𝒥.J).map (σ.toAlgHom.restrictScalars K)
            ((ofTC 𝒥.J).map ((geometricAbelianField K F k p n).val.restrictScalars K) Ψ) =
          (ofTC 𝒥.J).map ((geometricAbelianField K F k p n).val.restrictScalars K) Ψ →
        ∀ a ∈ geometricAbelianField K F k p n, σ a = a := by
  obtain ⟨ηP, -, hmono, hproj⟩ :=
    exists_genericPoint_localCover hF X ηX hηX 𝒥 k (X.rationalPointOfSpec x₀) p n P e
  have hN := constantCompositum_le_geometricAbelianField (K := K) (F := F) k p n
  let z := X.rationalPointOfSpec x₀
  let M := geometricAbelianField K F k p n
  let x := specMap M.val ≫ ηP ≫ e.hom
  have hΨ : (ofTC 𝒥.J).map (M.val.restrictScalars K)
      (jacReadoutOf 𝒥 (ηP ≫ e.hom ≫ LocalCover.toJac 𝒥 z (p ^ n))) =
        jacReadout 𝒥 (x ≫ LocalCover.toJac 𝒥 z (p ^ n)) := by
    rw [map_jacReadoutOf]
    simp only [x, Category.assoc]
  refine ⟨jacReadoutOf 𝒥 (ηP ≫ e.hom ≫ LocalCover.toJac 𝒥 z (p ^ n)), ?_, fun σ hσ hfix ↦ ?_⟩
  · have h : (x ≫ LocalCover.toJac 𝒥 z (p ^ n)) ^ (p ^ n) =
        (x ≫ LocalCover.toCurve 𝒥 z (p ^ n)) ≫ LocalCover.abelEmbedding 𝒥 z := by
      rw [← LocalCover.comp_mulMap k 𝒥, Category.assoc, ← LocalCover.toCurve_abelEmbedding,
        ← Category.assoc]
    rw [hΨ, jacReadout_pow, h, genericPoint_toCurve X ηX 𝒥 z (p ^ n) P e hN ηP hproj]
    exact jacReadout_abelJacobi X ηX 𝒥 z
  · rw [hΨ] at hfix
    exact fixed_of_fixed_jacReadout X ηX 𝒥 z (p ^ n) P e hN ηP hmono hproj σ hσ hfix

end SectionConjecture.Standard
