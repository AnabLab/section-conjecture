import SectionConjecture.Standard.IdeleClassDivisibility.SplitClassField
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.PrincipalIdeal

/-!
# The Hilbert class field in which given places split

Let `K` be a number field, `T` a set of finite places of `K` and `F ⊆ Kˢ` a finite Galois
extension of `K`. `splitHilbertField T F` is the largest subextension of the Hilbert class field of
`F` that is fixed by the elements of the decomposition groups above `T` that fix `F`.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

/-- An extension of number fields that is unramified at all places, finite and infinite. -/
structure IsUnramifiedEverywhere (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : Prop where
  finite : ∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal
  infinite : IsUnramifiedAtInfinitePlaces F E

section Unramified

variable {F M E : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field E]
  [NumberField E] [Algebra F M] [Algebra F E] [Algebra M E] [IsScalarTower F M E]

include F in
omit [NumberField F] [NumberField M] [NumberField E] in
theorem isScalarTower_ringOfIntegers : IsScalarTower (𝓞 F) (𝓞 M) (𝓞 E) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply RingOfIntegers.coe_injective
    exact IsScalarTower.algebraMap_apply F M E c

/-- Being unramified everywhere is transitive. -/
theorem IsUnramifiedEverywhere.trans (h₁ : IsUnramifiedEverywhere F M)
    (h₂ : IsUnramifiedEverywhere M E) : IsUnramifiedEverywhere F E := by
  have := isScalarTower_ringOfIntegers (F := F) (M := M) (E := E)
  refine ⟨fun w ↦ ?_, ?_⟩
  · have := h₁.finite (w.under (𝓞 M))
    have := h₂.finite w
    exact Algebra.IsUnramifiedAt.comp (w.under (𝓞 M)).asIdeal w.asIdeal
  · have := h₁.infinite
    have := h₂.infinite
    exact IsUnramifiedAtInfinitePlaces.trans F M E

/-- A subextension of an extension that is unramified everywhere is unramified everywhere. -/
theorem IsUnramifiedEverywhere.bot (h : IsUnramifiedEverywhere F E) :
    IsUnramifiedEverywhere F M := by
  have := isScalarTower_ringOfIntegers (F := F) (M := M) (E := E)
  refine ⟨fun w ↦ ?_, ?_⟩
  · obtain ⟨Q, _, _⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 E)))
    have : Algebra.IsUnramifiedAt (𝓞 F) Q :=
      h.finite ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
    exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) w.asIdeal Q
  · have := h.infinite
    exact IsUnramifiedAtInfinitePlaces.bot F M E

end Unramified

variable {K : Type} [Field K] [NumberField K] (T : Set (HeightOneSpectrum (𝓞 K)))
  (F : IntermediateField K (SeparableClosure K)) [NumberField F]

/-- The Galois group of `splitHilbertField`. -/
def splitHilbertGroup : Subgroup (AbsoluteGaloisGroup K) :=
  (hilbertClassFieldOver K F).fixingSubgroup ⊔
    Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup)

/-- The largest subextension of the Hilbert class field of `F` fixed by the elements of the
decomposition groups above `T` that fix `F`. -/
def splitHilbertField : IntermediateField K (SeparableClosure K) :=
  fixedField (splitHilbertGroup T F)

omit [NumberField K] in
/-- The Hilbert class field of `F` contains `F`. -/
theorem le_hilbertClassFieldOver : F ≤ hilbertClassFieldOver K F := fun x hx ↦
  algebraMap_mem_rayClassFieldOver K (Modulus.one F) (⟨x, hx⟩ : F)

/-- The group `splitHilbertGroup T F` fixes `F`. -/
theorem splitHilbertGroup_le : splitHilbertGroup T F ≤ F.fixingSubgroup :=
  sup_le (IntermediateField.fixingSubgroup_antitone (le_hilbertClassFieldOver F))
    ((Subgroup.closure_le _).2 Set.inter_subset_right)

/-- The group fixing `splitHilbertField T F` is `splitHilbertGroup T F`, which is open and hence
closed. -/
theorem fixingSubgroup_splitHilbertField :
    (splitHilbertField T F).fixingSubgroup = splitHilbertGroup T F := by
  have ho : IsOpen (splitHilbertGroup T F : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.isOpen_mono (H₁ := (hilbertClassFieldOver K F).fixingSubgroup) le_sup_left
      (IntermediateField.fixingSubgroup_isOpen _)
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨splitHilbertGroup T F, Subgroup.isClosed_of_isOpen _ ho⟩

/-- The field `splitHilbertField T F` contains `F`. -/
theorem le_splitHilbertField : F ≤ splitHilbertField T F := by
  rw [splitHilbertField, IntermediateField.le_iff_le]
  exact splitHilbertGroup_le T F

/-- The field `splitHilbertField T F` lies in the Hilbert class field of `F`. -/
theorem splitHilbertField_le : splitHilbertField T F ≤ hilbertClassFieldOver K F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (hilbertClassFieldOver K F)]
  exact IntermediateField.fixedField_antitone le_sup_left

/-- The field `splitHilbertField T F` is finite over `K`, as a subfield of the Hilbert class field
of `F`. -/
instance : NumberField (splitHilbertField T F) := by
  have : FiniteDimensional K (splitHilbertField T F) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (splitHilbertField_le T F)).toLinearMap
      (IntermediateField.inclusion (splitHilbertField_le T F)).injective
  exact NumberField.of_module_finite K _

/-- An element of a decomposition group above `T` that fixes `F` fixes `splitHilbertField T F`. -/
theorem mem_fixingSubgroup_splitHilbertField {g : AbsoluteGaloisGroup K}
    (hg : g ∈ decompositionSet T) (hgF : g ∈ F.fixingSubgroup) :
    g ∈ (splitHilbertField T F).fixingSubgroup := by
  rw [fixingSubgroup_splitHilbertField]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure ⟨hg, hgF⟩)

/-- If `F` is Galois over `K`, then so is `splitHilbertField T F`: both groups that generate
`splitHilbertGroup T F` are stable under conjugation. -/
instance [IsGalois K F] : IsGalois K (splitHilbertField T F) := by
  rw [← InfiniteGalois.normal_iff_isGalois, fixingSubgroup_splitHilbertField]
  have h1 : (hilbertClassFieldOver K F).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois _).2 inferInstance
  have h2 : F.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance
  have h3 : (Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup)).Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    have h : Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup) ≤
        (Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup)).comap
          (MulAut.conj g).toMonoidHom :=
      (Subgroup.closure_le _).2 fun x hx ↦ Subgroup.subset_closure
        ⟨conj_mem_decompositionSet hx.1 g, h2.conj_mem x hx.2 g⟩
    exact h hn
  exact Subgroup.sup_normal _ _

section Commutator

/-- If all commutators of `Gal(Ω/F)` fix the intermediate field `A`, then `A/F` is abelian. -/
theorem isAbelianGalois_of_forall_commutator_mem {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] (A : IntermediateField F Ω)
    (h : ∀ a b : Gal(Ω/F), a * b * a⁻¹ * b⁻¹ ∈ A.fixingSubgroup) : IsAbelianGalois F A := by
  have hn : A.fixingSubgroup.Normal := ⟨fun n hn g ↦ by
    have := mul_mem (h g n) hn
    rwa [inv_mul_cancel_right] at this⟩
  have hG : IsGalois F A := (InfiniteGalois.normal_iff_isGalois _).1 hn
  have hN : Normal F A := hG.to_normal
  have : IsMulCommutative Gal(A/F) := ⟨⟨fun a b ↦ by
    obtain ⟨a, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := A) Ω a
    obtain ⟨b, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := A) Ω b
    have h1 : AlgEquiv.restrictNormalHom A (a * b * a⁻¹ * b⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker]
      exact h a b
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1⟩⟩
  exact {}

variable {F}
variable {A : IntermediateField K (SeparableClosure K)} [Algebra F A]
  [IsScalarTower F A (SeparableClosure K)]

omit [NumberField K] [NumberField F] in
/-- If `A/F` is abelian, commutators of elements of `Gal(Kˢ/F)` fix `A`. -/
theorem commutator_mem_fixingSubgroup [IsAbelianGalois F A] {a b : AbsoluteGaloisGroup K}
    (ha : a ∈ F.fixingSubgroup) (hb : b ∈ F.fixingSubgroup) :
    a * b * a⁻¹ * b⁻¹ ∈ A.fixingSubgroup := by
  let φ : F.fixingSubgroup →* Gal(A/F) :=
    (AlgEquiv.restrictNormalHom A).comp (fixingSubgroupEquiv F).toMonoidHom
  let c : F.fixingSubgroup := ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹
  have hc : φ c = 1 := by
    simp only [c, map_mul, map_inv]
    rw [mul_comm' (φ ⟨a, ha⟩) (φ ⟨b, hb⟩)]
    group
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_
  have h := (fixingSubgroupEquiv F c).restrictNormal_commutes A ⟨x, hx⟩
  have h' : (fixingSubgroupEquiv F c).restrictNormal A = 1 := hc
  rw [h'] at h
  exact h.symm

omit [NumberField K] [NumberField F] in
/-- If the commutators of elements of `Gal(Kˢ/F)` fix `A`, then `A/F` is abelian. -/
theorem isAbelianGalois_of_commutator_mem
    (h : ∀ a ∈ F.fixingSubgroup, ∀ b ∈ F.fixingSubgroup, a * b * a⁻¹ * b⁻¹ ∈ A.fixingSubgroup) :
    IsAbelianGalois F A := by
  let A' : IntermediateField F (SeparableClosure K) :=
    (IsScalarTower.toAlgHom F A (SeparableClosure K)).fieldRange
  have hA' (x : SeparableClosure K) : x ∈ A' ↔ x ∈ A :=
    ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hle (a b : Gal(SeparableClosure K/F)) : a * b * a⁻¹ * b⁻¹ ∈ A'.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx ↦ ?_
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1
      (h _ ((fixingSubgroupEquiv F).symm a).2 _ ((fixingSubgroupEquiv F).symm b).2) x
      ((hA' x).1 hx)
  have : IsAbelianGalois F A' := isAbelianGalois_of_forall_commutator_mem A' hle
  exact IsAbelianGalois.of_algHom
    (IsScalarTower.toAlgHom F A (SeparableClosure K)).equivFieldRange.toAlgHom

end Commutator

section PrincipalIdeal

/-- The norms from `splitHilbertField T F` to `F` are classes of units outside `T`. -/
theorem exists_sIdeles_of_mem_range_norm_splitHilbertField [IsGalois K F]
    [Algebra F (splitHilbertField T F)]
    [IsScalarTower F (splitHilbertField T F) (SeparableClosure K)] {c : IdeleClassGroup (𝓞 F) F}
    (hc : c ∈ (ideleClassNormMap F (splitHilbertField T F) :
      IdeleClassGroup (𝓞 (splitHilbertField T F)) (splitHilbertField T F) →*
        IdeleClassGroup (𝓞 F) F).range) :
    ∃ s ∈ sIdeles F T, (s : IdeleClassGroup (𝓞 F) F) = c := by
  let _ := algebraRayClassFieldOver K (Modulus.one F)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one F)
  let _ : Algebra (splitHilbertField T F) (hilbertClassFieldOver K F) :=
    (IntermediateField.inclusion (splitHilbertField_le T F)).toRingHom.toAlgebra
  have : IsScalarTower (splitHilbertField T F) (hilbertClassFieldOver K F) (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine exists_sIdeles_of_mem_range_norm F (splitHilbertField T F) (hilbertClassFieldOver K F)
    (fixingSubgroup_splitHilbertField T F).le (fun c hc ↦ ?_) hc
  rw [range_ideleClassNormMap_rayClassFieldOver, mem_raySubgroup_iff] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  exact ⟨x, mem_sIdeles_iff.2 fun w _ ↦ mem_ideleCongruenceSubgroup_one_iff.1 hx w, rfl⟩

/-- `splitHilbertField T F` is abelian over `F`. -/
theorem isAbelianGalois_splitHilbertField [Algebra F (splitHilbertField T F)]
    [IsScalarTower F (splitHilbertField T F) (SeparableClosure K)] :
    IsAbelianGalois F (splitHilbertField T F) := by
  let _ := algebraRayClassFieldOver K (Modulus.one F)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one F)
  exact isAbelianGalois_of_commutator_mem fun a ha b hb ↦
    IntermediateField.fixingSubgroup_antitone (splitHilbertField_le T F)
      (commutator_mem_fixingSubgroup (A := hilbertClassFieldOver K F) ha hb)

/-- `splitHilbertField T F` is unramified over `F`. -/
theorem isUnramifiedEverywhere_splitHilbertField [Algebra F (splitHilbertField T F)]
    [IsScalarTower F (splitHilbertField T F) (SeparableClosure K)] :
    IsUnramifiedEverywhere F (splitHilbertField T F) := by
  let _ := algebraRayClassFieldOver K (Modulus.one F)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one F)
  let _ : Algebra (splitHilbertField T F) (hilbertClassFieldOver K F) :=
    (IntermediateField.inclusion (splitHilbertField_le T F)).toRingHom.toAlgebra
  have : IsScalarTower (splitHilbertField T F) (hilbertClassFieldOver K F) (SeparableClosure K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := isScalarTower_intermediate F (splitHilbertField T F) (hilbertClassFieldOver K F)
  have h := isAdmissibleModulus_one_iff.1 (isAdmissibleModulus_rayClassFieldOver K (Modulus.one F))
  exact IsUnramifiedEverywhere.bot (E := hilbertClassFieldOver K F) ⟨h.1, h.2⟩

/-- An unramified abelian extension of `F` fixed by the elements of the decomposition groups above
`T` that fix `F` lies in `splitHilbertField T F`. -/
theorem fixingSubgroup_splitHilbertField_le (A : IntermediateField K (SeparableClosure K))
    [NumberField A] [Algebra F A] [IsScalarTower F A (SeparableClosure K)] [IsAbelianGalois F A]
    (hA : IsUnramifiedEverywhere F A)
    (hT : ∀ g ∈ decompositionSet T, g ∈ F.fixingSubgroup → g ∈ A.fixingSubgroup) :
    (splitHilbertField T F).fixingSubgroup ≤ A.fixingSubgroup := by
  rw [fixingSubgroup_splitHilbertField]
  refine sup_le (IntermediateField.fixingSubgroup_antitone ?_)
    ((Subgroup.closure_le _).2 fun g hg ↦ hT g hg.1 hg.2)
  have h := (isAdmissibleModulus_iff_le_rayClassFieldOver K (Modulus.one F)
    (IsScalarTower.toAlgHom F A (SeparableClosure K))).1
      (isAdmissibleModulus_one_iff.2 ⟨hA.finite, hA.infinite⟩)
  exact fun x hx ↦ h ⟨⟨x, hx⟩, rfl⟩

/-- If `E/F` is abelian, the preimage of the commutator subgroup of a layer above `F` that contains
`E` fixes `E`. -/
theorem subgroupGround_commutator_le {F E : IntermediateField K (SeparableClosure K)}
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)] [IsAbelianGalois F E]
    (Lay : NormalLayer (AbsoluteGaloisGroup K))
    (hF : Lay.ground.toSubgroup = F.fixingSubgroup)
    (hL : Lay.top.toSubgroup ≤ E.fixingSubgroup) :
    Lay.subgroupGround (commutator Lay.Gal) ≤ E.fixingSubgroup := by
  intro g hg
  obtain ⟨hgF, hgc⟩ := (Lay.mem_subgroupGround _).1 hg
  have hle : (commutator Lay.Gal).comap (QuotientGroup.mk' Lay.relativeTop) ≤
      E.fixingSubgroup.subgroupOf Lay.ground.toSubgroup := by
    have h1 : commutator Lay.Gal =
        (commutator Lay.ground.toSubgroup).map (QuotientGroup.mk' Lay.relativeTop) := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    rw [h1, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    refine sup_le ?_ fun x hx ↦ hL hx
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    exact commutator_mem_fixingSubgroup (hF.le a.2) (hF.le b.2)
  exact hle (show (⟨g, hgF⟩ : Lay.ground) ∈ _ from hgc)

omit [NumberField F] in
/-- Commutators of elements of the ground group lie in the preimage of the commutator subgroup. -/
theorem commutator_mem_subgroupGround (Lay : NormalLayer (AbsoluteGaloisGroup K))
    {a b : AbsoluteGaloisGroup K} (ha : a ∈ Lay.ground.toSubgroup)
    (hb : b ∈ Lay.ground.toSubgroup) :
    a * b * a⁻¹ * b⁻¹ ∈ Lay.subgroupGround (commutator Lay.Gal) :=
  (Lay.mem_subgroupGround _).2
    ⟨mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
      Subgroup.commutator_mem_commutator (g₁ := (QuotientGroup.mk ⟨a, ha⟩ : Lay.Gal))
        (g₂ := (QuotientGroup.mk ⟨b, hb⟩ : Lay.Gal)) (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

omit [NumberField F] in
/-- Let `F ⊆ E ⊆ L` with `E/F` abelian. If `E` contains every abelian extension `A` of `F` inside
`L`, then `E` is the fixed field of the commutator subgroup of the layer `L/F`. -/
theorem fixedField_commutator_eq {F E L : IntermediateField K (SeparableClosure K)}
    [NumberField L] [Algebra F E] [IsScalarTower F E (SeparableClosure K)] [IsAbelianGalois F E]
    (hFE : F ≤ E) (hEL : E ≤ L) (Lay : NormalLayer (AbsoluteGaloisGroup K))
    (hF : Lay.ground.toSubgroup = F.fixingSubgroup) (hL : Lay.top.toSubgroup = L.fixingSubgroup)
    (hmax : ∀ (A : IntermediateField K (SeparableClosure K)) [NumberField A] [Algebra F A]
      [IsScalarTower F A (SeparableClosure K)] [IsAbelianGalois F A], A ≤ L → A ≤ E) :
    fixedField (Lay.subgroupLayer (commutator Lay.Gal)).ground.toSubgroup = E := by
  let P : Subgroup (AbsoluteGaloisGroup K) := Lay.subgroupGround (commutator Lay.Gal)
  have hLP : L.fixingSubgroup ≤ P := hL.symm.le.trans (Lay.top_le_subgroupGround _)
  have hPE : P ≤ E.fixingSubgroup :=
    subgroupGround_commutator_le Lay hF
      (hL.le.trans (IntermediateField.fixingSubgroup_antitone hEL))
  let A : IntermediateField K (SeparableClosure K) := fixedField P
  have hAP : A.fixingSubgroup = P := by
    have ho : IsOpen (P : Set (AbsoluteGaloisGroup K)) :=
      Subgroup.isOpen_mono hLP (IntermediateField.fixingSubgroup_isOpen _)
    exact InfiniteGalois.fixingSubgroup_fixedField ⟨P, Subgroup.isClosed_of_isOpen _ ho⟩
  have hEA : E ≤ A := (IntermediateField.le_iff_le _ _).2 hPE
  have hAL : A ≤ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact IntermediateField.fixedField_antitone hLP
  let _ : Algebra F A := (IntermediateField.inclusion (hFE.trans hEA)).toRingHom.toAlgebra
  have : IsScalarTower F A (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K A :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hAL).toLinearMap
      (IntermediateField.inclusion hAL).injective
  have : NumberField A := NumberField.of_module_finite K A
  have : IsAbelianGalois F A := isAbelianGalois_of_commutator_mem fun a ha b hb ↦ by
    rw [hAP]
    exact commutator_mem_subgroupGround Lay (hF.ge ha) (hF.ge hb)
  exact le_antisymm (hmax A hAL) hEA

/-- An abelian extension `A` of `F` inside `splitHilbertField T (splitHilbertField T F)` lies in
`splitHilbertField T F`. -/
theorem le_splitHilbertField_of_le [IsGalois K F] (A : IntermediateField K (SeparableClosure K))
    [NumberField A] [Algebra F A] [IsScalarTower F A (SeparableClosure K)] [IsAbelianGalois F A]
    {E L : IntermediateField K (SeparableClosure K)} [NumberField E] [NumberField L]
    (hE : E = splitHilbertField T F) (hL : L = splitHilbertField T E) (hAL : A ≤ L) :
    A ≤ E := by
  have hFE : F ≤ E := hE ▸ le_splitHilbertField T F
  have hEL : E ≤ L := hL ▸ le_splitHilbertField T E
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have : IsScalarTower F E (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower E L (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra F L := (IntermediateField.inclusion (hFE.trans hEL)).toRingHom.toAlgebra
  have : IsScalarTower F L (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra A L := (IntermediateField.inclusion hAL).toRingHom.toAlgebra
  have : IsScalarTower A L (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := isScalarTower_intermediate F E L
  have := isScalarTower_intermediate F A L
  have h1 : IsUnramifiedEverywhere F E := by
    subst hE
    exact isUnramifiedEverywhere_splitHilbertField T F
  have h2 : IsUnramifiedEverywhere E L := by
    subst hL
    exact isUnramifiedEverywhere_splitHilbertField T E
  have hfix := fixingSubgroup_splitHilbertField_le T F A (h1.trans h2).bot fun g hg hgF ↦ by
    have hgE : g ∈ E.fixingSubgroup := hE ▸ mem_fixingSubgroup_splitHilbertField T F hg hgF
    have hgL : g ∈ L.fixingSubgroup := hL ▸ mem_fixingSubgroup_splitHilbertField T E hg hgE
    exact IntermediateField.fixingSubgroup_antitone hAL hgL
  rw [← InfiniteGalois.fixedField_fixingSubgroup A, ← InfiniteGalois.fixedField_fixingSubgroup E,
    hE]
  exact IntermediateField.fixedField_antitone hfix

/-- **Principal ideal theorem for the Hilbert class field in which the places above `T` split.**
Every idèle class of `F` becomes in `E = splitHilbertField T F` the class of an idèle that is a unit
outside the places above `T`. -/
theorem exists_sIdeles_ideleClassExtension [IsGalois K F]
    {E : IntermediateField K (SeparableClosure K)} [NumberField E] (hE : E = splitHilbertField T F)
    [Algebra F E] [IsScalarTower F E (SeparableClosure K)] (c : IdeleClassGroup (𝓞 F) F) :
    ∃ s ∈ sIdeles E T, (s : IdeleClassGroup (𝓞 E) E) = ideleClassExtension F E c := by
  have hGE : IsGalois K E := by
    subst hE
    infer_instance
  have hab : IsAbelianGalois F E := by
    subst hE
    exact isAbelianGalois_splitHilbertField T F
  have hFE : F ≤ E := hE ▸ le_splitHilbertField T F
  obtain ⟨L, hL⟩ : ∃ L, L = splitHilbertField T E := ⟨_, rfl⟩
  have hNL : NumberField L := by
    subst hL
    infer_instance
  have hGL : IsGalois K L := by
    subst hL
    infer_instance
  have hEL : E ≤ L := hL ▸ le_splitHilbertField T E
  let _ : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower E L (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Lay : NormalLayer (AbsoluteGaloisGroup K) :=
    { ground := ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen⟩
      top := ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen⟩
      top_le_ground := IntermediateField.fixingSubgroup_antitone (hFE.trans hEL)
      normal := ((InfiniteGalois.normal_iff_isGalois L).2 inferInstance).subgroupOf _ }
  have h := ideleClassExtension_mem_range_ideleClassNormMap_commutator (E := E) (L := L) Lay
    (InfiniteGalois.fixedField_fixingSubgroup F)
    (fixedField_commutator_eq hFE hEL Lay rfl rfl fun A _ _ _ _ hA ↦
      le_splitHilbertField_of_le T F A hE hL hA)
    (InfiniteGalois.fixedField_fixingSubgroup L) c
  subst hL
  exact exists_sIdeles_of_mem_range_norm_splitHilbertField T E h

end PrincipalIdeal

end SectionConjecture.Standard
