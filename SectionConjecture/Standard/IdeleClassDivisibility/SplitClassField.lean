import SectionConjecture.Standard.IdeleClassDivisibility.DecompositionSet
import SectionConjecture.Standard.IdeleClassFormation.RayLayer
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.ClassFields.HilbertTower
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.LocalArtin.Compatibility

/-!
# The principal ideal theorem for the Hilbert class field in which places split

Let `K` be a number field, `T` a set of finite places of `K` and `F/K` a finite Galois extension
inside `Kˢ`. The subextension `E` of the Hilbert class field of `F` fixed by the decomposition
groups above `T` is the maximal unramified abelian extension of `F` in which all places above `T`
split completely. The principal ideal theorem for `E` says that every idèle class of `F` becomes in
`E` the class of an idèle that is a unit outside the places above `T`. This file describes the
elements of `Gal(E/F)` that are Artin symbols of such idèles; the theorem itself is
`exists_sIdeles_ideleClassExtension` in the file `SplitHilbertField`. The proof is the usual one,
by Furtwängler's transfer theorem (Artin–Tate, *Class Field Theory*, Ch. XIII, §4).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

/-- **The global Artin map is compatible with restriction** to a Galois subextension. -/
theorem map_globalArtinMap {F : Type} [Field F] [NumberField F] {M E : Type} [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (ι : E →ₐ[F] SeparableClosure F) (ι' : M →ₐ[F] SeparableClosure F)
    (f : M →ₐ[F] E) (c : IdeleClassGroup (𝓞 F) F) :
    (Abelianization.map f.restrictNormalHom).toAdditive (globalArtinMap F E ι (.ofMul c)) =
      globalArtinMap F M ι' (.ofMul c) := by
  induction c using QuotientGroup.induction_on with
  | H a =>
    rw [← sub_eq_zero]
    refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
    let χ' : Additive (Abelianization Gal(M/F)) →+ AddCircle (1 : ℚ) := χ
    change χ' _ = 0
    rw [map_sub, sub_eq_zero]
    have h1 := apply_globalArtinMap_eq_finsum F E ι
      (χ'.comp (Abelianization.map f.restrictNormalHom).toAdditive) a
    have h2 := apply_globalArtinMap_eq_finsum F M ι' χ' a
    refine h1.trans (Eq.trans ?_ h2.symm)
    congr 1
    · refine finsum_congr fun v ↦ congrArg χ' ?_
      rw [← localArtinAt_comp v f]
      rfl
    · refine Finset.sum_congr rfl fun v _ ↦ congrArg χ' ?_
      rw [← infiniteLocalArtinAt_comp v f]
      rfl

/-- If `σ` represents the Artin symbol of `c` in `Gal(E/F)^ab`, then its restriction represents the
Artin symbol of `c` in `Gal(M/F)^ab`. -/
theorem globalArtinMap_restrict {F : Type} [Field F] [NumberField F] {M E : Type} [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (ι : E →ₐ[F] SeparableClosure F) (ι' : M →ₐ[F] SeparableClosure F)
    (f : M →ₐ[F] E) {c : IdeleClassGroup (𝓞 F) F} {σ : Gal(E/F)}
    (hσ : globalArtinMap F E ι (.ofMul c) = .ofMul (Abelianization.of σ)) :
    globalArtinMap F M ι' (.ofMul c) = .ofMul (Abelianization.of (f.restrictNormalHom σ)) := by
  rw [← map_globalArtinMap ι ι' f c, hσ]
  rfl

/-- An element representing a trivial Artin symbol of an abelian extension is trivial. -/
theorem eq_one_of_globalArtinMap_eq {F : Type} [Field F] [NumberField F] {M : Type} [Field M]
    [NumberField M] [Algebra F M] [IsAbelianGalois F M] (ι : M →ₐ[F] SeparableClosure F)
    {c : IdeleClassGroup (𝓞 F) F} {σ : Gal(M/F)}
    (hσ : globalArtinMap F M ι (.ofMul c) = .ofMul (Abelianization.of σ))
    (hc : c ∈ (ideleClassNormMap F M :
      IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 F) F).range) : σ = 1 := by
  rw [(globalArtinMap_eq_zero_iff F M ι c).2 hc] at hσ
  have h1 : σ ∈ commutator Gal(M/F) := by
    rw [← Abelianization.ker_of]
    exact hσ.symm
  rwa [commutator_eq_bot, Subgroup.mem_bot] at h1

section SymbolGroup

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] (C : Subgroup (IdeleGroup (𝓞 F) F)) (ι : E →ₐ[F] SeparableClosure F)

/-- The class of `σ ∈ Gal(E/F)` in `Gal(E/F)^ab` is the Artin symbol of an idèle in `C`. -/
def IsSymbolOf (σ : Gal(E/F)) : Prop :=
  ∃ s ∈ C, globalArtinMap F E ι (.ofMul (s : IdeleClassGroup (𝓞 F) F)) =
    .ofMul (Abelianization.of σ)

/-- The subgroup of `Gal(E/F)` of all elements with `IsSymbolOf`. -/
def symbolSubgroup : Subgroup Gal(E/F) where
  carrier := {σ | IsSymbolOf C ι σ}
  mul_mem' := by
    rintro σ σ' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', mul_mem hs hs', ?_⟩
    rw [map_mul, ofMul_mul, ← h, ← h', ← map_add]
    rfl
  one_mem' := ⟨1, one_mem _, by
    rw [map_one, ofMul_one]
    exact (globalArtinMap F E ι).map_zero⟩
  inv_mem' := by
    rintro σ ⟨s, hs, h⟩
    refine ⟨s⁻¹, inv_mem hs, ?_⟩
    rw [map_inv, ofMul_inv, ← h, ← map_neg]
    rfl

/-- Membership in `symbolSubgroup`. -/
theorem mem_symbolSubgroup_iff (σ : Gal(E/F)) :
    σ ∈ symbolSubgroup C ι ↔ IsSymbolOf C ι σ :=
  Iff.rfl

/-- If all norms from `E` are classes of elements of `C`, and the Artin symbol of `c` is that of an
element of `C`, then `c` is the class of an element of `C`. -/
theorem exists_mk_eq_of_mem_symbolSubgroup
    (hH : ∀ c ∈ (ideleClassNormMap F E :
      IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range,
        ∃ s ∈ C, (s : IdeleClassGroup (𝓞 F) F) = c)
    {c : IdeleClassGroup (𝓞 F) F} {σ : Gal(E/F)}
    (hc : globalArtinMap F E ι (.ofMul c) = .ofMul (Abelianization.of σ))
    (hσ : σ ∈ symbolSubgroup C ι) : ∃ s ∈ C, (s : IdeleClassGroup (𝓞 F) F) = c := by
  obtain ⟨s, hs, hsσ⟩ := hσ
  have hcs : c / (s : IdeleClassGroup (𝓞 F) F) ∈ (ideleClassNormMap F E :
      IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range := by
    rw [← globalArtinMap_eq_zero_iff F E ι]
    have h := (globalArtinMap F E ι).map_add (.ofMul (c / (s : IdeleClassGroup (𝓞 F) F)))
      (.ofMul (s : IdeleClassGroup (𝓞 F) F))
    rw [← ofMul_mul, div_mul_cancel, hsσ, hc] at h
    exact right_eq_add.1 h
  obtain ⟨s', hs', h'⟩ := hH _ hcs
  exact ⟨s' * s, mul_mem hs' hs, by rw [QuotientGroup.mk_mul, h', div_mul_cancel]⟩

end SymbolGroup

variable {K : Type} [Field K] [NumberField K] (T : Set (HeightOneSpectrum (𝓞 K)))

section Symbols

variable (F E : IntermediateField K (SeparableClosure K)) [NumberField F] [NumberField E]
  [Algebra F E] [IsScalarTower F E (SeparableClosure K)] [IsGalois F E]

variable {T F E}

/-- If an element of a decomposition group above `T` acts on `E` as `σ ∈ Gal(E/F)`, then the class
of `σ` is the Artin symbol of an idèle of `F` concentrated at a place above `T`. -/
theorem mem_symbolSubgroup_of_mem_decompositionSet [IsGalois K E]
    (ι : E →ₐ[F] SeparableClosure F) {g : AbsoluteGaloisGroup K} (hg : g ∈ decompositionSet T)
    (σ : Gal(E/F)) (hσ : ∀ x : E, g x = σ x) : σ ∈ symbolSubgroup (sIdeles F T) ι := by
  obtain ⟨w, hw, x, hx⟩ := exists_localArtinAt_eq F E hg σ hσ
  refine (mem_symbolSubgroup_iff _ ι σ).2 ⟨IdeleGroup.ofAdicCompletion (𝓞 F) F w x, ?_, ?_⟩
  · rw [mem_sIdeles_iff]
    intro w' hw'
    have hne : w' ≠ w := by
      rintro rfl
      exact hw' hw
    rw [ideleFiniteCoord_ofAdicCompletion_of_ne w' hne, Units.val_one, map_one]
  · rw [globalArtinMap_local, hx]

end Symbols

section Tower

variable {T}
variable (F E H : IntermediateField K (SeparableClosure K)) [NumberField F] [NumberField E]
  [NumberField H] [Algebra F E] [IsScalarTower F E (SeparableClosure K)]
  [Algebra F H] [IsScalarTower F H (SeparableClosure K)]
  [Algebra E H] [IsScalarTower E H (SeparableClosure K)]
  [IsGalois K H] [IsAbelianGalois F H]

omit [NumberField K] [NumberField F] [NumberField E] [NumberField H] [IsGalois K H]
  [IsAbelianGalois F H] in
/-- Compatible algebra structures on intermediate fields form a tower. -/
theorem isScalarTower_intermediate : IsScalarTower F E H :=
  IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext <| by
    have h1 := IsScalarTower.algebraMap_apply F H (SeparableClosure K) c
    have h2 := IsScalarTower.algebraMap_apply F E (SeparableClosure K) c
    have h3 := IsScalarTower.algebraMap_apply E H (SeparableClosure K) (algebraMap F E c)
    exact h1.symm.trans (h2.trans h3)

omit [IsAbelianGalois F H] in
/-- Every element of the group generated by `Gal(Kˢ/H)` and the elements of `Gal(Kˢ/F)` in
decomposition groups above `T` acts on `H` as an element of `symbolSubgroup`. -/
theorem exists_mem_symbolSubgroup [IsGalois F H] (ι : H →ₐ[F] SeparableClosure F)
    {g : AbsoluteGaloisGroup K} (hg : g ∈ H.fixingSubgroup ⊔
      Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup)) :
    ∃ σ ∈ symbolSubgroup (sIdeles F T) ι, ∀ x : H, g x = σ x := by
  let Q : Subgroup (AbsoluteGaloisGroup K) :=
    { carrier := {g | ∃ σ ∈ symbolSubgroup (sIdeles F T) ι, ∀ x : H, g x = σ x}
      mul_mem' := by
        rintro a b ⟨σ, hσ, ha⟩ ⟨σ', hσ', hb⟩
        refine ⟨σ * σ', mul_mem hσ hσ', fun x ↦ ?_⟩
        rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb, ha]
      one_mem' := ⟨1, one_mem _, fun _ ↦ rfl⟩
      inv_mem' := by
        rintro a ⟨σ, hσ, ha⟩
        refine ⟨σ⁻¹, inv_mem hσ, fun x ↦ a.injective ?_⟩
        rw [ha, AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
          AlgEquiv.apply_symm_apply] }
  have hQ : H.fixingSubgroup ⊔ Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup) ≤ Q := by
    refine sup_le (fun t ht ↦ ?_) ((Subgroup.closure_le _).2 ?_)
    · exact ⟨1, one_mem _, fun x ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).1 ht x x.2⟩
    · rintro t ⟨ht, htF⟩
      have ht' (x : H) : t x = ((AlgEquiv.restrictNormalHom H t : Gal(H/K)) x : H) :=
        (t.restrictNormal_commutes H x).symm
      let s : Gal(H/F) :=
        { (AlgEquiv.restrictNormalHom H t : Gal(H/K)).toRingEquiv with
          commutes' := fun c ↦ Subtype.ext <| (ht' _).symm.trans <| by
            have h1 : ((algebraMap F H c : H) : SeparableClosure K) = c :=
              (IsScalarTower.algebraMap_apply F H (SeparableClosure K) c).symm
            exact (congrArg t h1).trans
              (((IntermediateField.mem_fixingSubgroup_iff _ _).1 htF c c.2).trans h1.symm) }
      exact ⟨s, mem_symbolSubgroup_of_mem_decompositionSet ι ht s ht', ht'⟩
  exact hQ hg

omit [IsAbelianGalois F H] [NumberField E] [IsScalarTower F E (SeparableClosure K)] in
/-- If `Gal(Kˢ/E)` is generated by `Gal(Kˢ/H)` and by elements of decomposition groups above `T`,
then every element of `Gal(H/F)` that is trivial on `E` lies in `symbolSubgroup`. -/
theorem mem_symbolSubgroup_of_restrict_eq_one [IsScalarTower F E H] [IsGalois F H] [Normal F E]
    (ι : H →ₐ[F] SeparableClosure F)
    (hE : E.fixingSubgroup ≤ H.fixingSubgroup ⊔
      Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup))
    (σ : Gal(H/F)) (hσ : (IsScalarTower.toAlgHom F E H).restrictNormalHom σ = 1) :
    σ ∈ symbolSubgroup (sIdeles F T) ι := by
  have := isScalarTower_base F H
  let g : AbsoluteGaloisGroup K := (σ.restrictScalars K).liftNormal (SeparableClosure K)
  have hg (x : H) : g x = σ x := (σ.restrictScalars K).liftNormal_commutes (SeparableClosure K) x
  have hgE : g ∈ E.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_
    have h1 : ((algebraMap E H ⟨y, hy⟩ : H) : SeparableClosure K) = y :=
      (IsScalarTower.algebraMap_apply E H (SeparableClosure K) ⟨y, hy⟩).symm
    have h2 := AlgHom.restrictNormalHom_commutes (IsScalarTower.toAlgHom F E H) σ ⟨y, hy⟩
    rw [hσ] at h2
    rw [← h1, hg]
    exact congrArg Subtype.val h2.symm
  obtain ⟨σ', hσC, hσg⟩ := exists_mem_symbolSubgroup F H ι (hE hgE)
  have hσσ : σ' = σ := AlgEquiv.ext fun x ↦ Subtype.ext ((hσg x).symm.trans (hg x))
  exact hσσ ▸ hσC

/-- Let `F ⊆ E ⊆ H` with `H/F` abelian, `H/K` Galois, such that `Gal(Kˢ/E)` is generated by
`Gal(Kˢ/H)` and by elements of decomposition groups above `T`, and such that the norms from `H`
are classes of units outside `T`. Then so are the norms from `E`. -/
theorem exists_sIdeles_of_mem_range_norm
    (hE : E.fixingSubgroup ≤ H.fixingSubgroup ⊔
      Subgroup.closure (decompositionSet T ∩ F.fixingSubgroup))
    (hH : ∀ c ∈ (ideleClassNormMap F H :
      IdeleClassGroup (𝓞 H) H →* IdeleClassGroup (𝓞 F) F).range,
        ∃ s ∈ sIdeles F T, (s : IdeleClassGroup (𝓞 F) F) = c)
    {c : IdeleClassGroup (𝓞 F) F}
    (hc : c ∈ (ideleClassNormMap F E :
      IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 F) F).range) :
    ∃ s ∈ sIdeles F T, (s : IdeleClassGroup (𝓞 F) F) = c := by
  have := isScalarTower_intermediate F E H
  have := isScalarTower_base F H
  have := isScalarTower_base F E
  let f : E →ₐ[F] H := IsScalarTower.toAlgHom F E H
  have : IsAbelianGalois F E := IsAbelianGalois.of_algHom f
  let ι : H →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let ι' : E →ₐ[F] SeparableClosure F := ι.comp f
  -- a representative of the symbol of `c`
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s := commutator Gal(H/F))
    (globalArtinMap F H ι (.ofMul c)).toMul
  have hσ' : globalArtinMap F H ι (.ofMul c) = .ofMul (Abelianization.of σ) := hσ.symm
  have hσE : f.restrictNormalHom σ = 1 :=
    eq_one_of_globalArtinMap_eq ι' (globalArtinMap_restrict ι ι' f hσ') hc
  exact exists_mk_eq_of_mem_symbolSubgroup _ ι hH hσ'
    (mem_symbolSubgroup_of_restrict_eq_one F E H ι hE σ hσE)

end Tower

end SectionConjecture.Standard
