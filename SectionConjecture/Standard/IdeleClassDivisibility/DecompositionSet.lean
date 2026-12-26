import SectionConjecture.Standard.IdeleClassFormation.UnitComparison
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.IdeleLocalization
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.LocalArtin.FinitePlace

/-!
# The decomposition groups above a finite set of primes

Let `K` be a number field and `T` a set of finite places of `K`. The elements of the decomposition
groups of `Gal(Kˢ/K)` at the places above `T` are the images of the local Galois groups `G_{K_v}`,
`v ∈ T`, under all embeddings `Kˢ → K_vˢ` (`decompositionSet`). This file relates them to the local
Artin symbols of a finite abelian extension `E/F` with `E/K` Galois: the symbols at the places of
`F` above `T` vanish exactly when every element of a decomposition group above `T` that fixes `F`
fixes `E` (`localArtinAt_eq_one_of_decompositionSet`, `mem_fixingSubgroup_of_localArtinAt`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField TauCeti
  TauCeti.ClassFieldTheory
open scoped AdicCompletionExtension Pointwise

variable {K : Type} [Field K] [NumberField K] (T : Set (HeightOneSpectrum (𝓞 K)))

/-- The union of the decomposition groups of `Gal(Kˢ/K)` at the places above `T`. -/
def decompositionSet : Set (AbsoluteGaloisGroup K) :=
  {g | ∃ v ∈ T, ∃ (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : AbsoluteGaloisGroup (v.adicCompletion K)), absoluteGaloisGroupMap τ h = g}

variable {T}

/-- The union of the decomposition groups above `T` is stable under conjugation. -/
theorem conj_mem_decompositionSet {g : AbsoluteGaloisGroup K} (hg : g ∈ decompositionSet T)
    (ρ : AbsoluteGaloisGroup K) : ρ * g * ρ⁻¹ ∈ decompositionSet T := by
  obtain ⟨v, hv, τ, h, rfl⟩ := hg
  refine ⟨v, hv, τ.comp (ρ⁻¹ : AbsoluteGaloisGroup K), h, ?_⟩
  rw [absoluteGaloisGroupMap_comp, inv_inv]

section Place

variable {v : HeightOneSpectrum (𝓞 K)} (E : IntermediateField K (SeparableClosure K))
  [NumberField E]

/-- An embedding of separable closures inducing a given place `u` of `E`. -/
private theorem exists_embedding (u : HeightOneSpectrum (𝓞 E)) [u.asIdeal.LiesOver v.asIdeal] :
    ∃ (τ' : u.adicCompletion E →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K))
      (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K)),
      ∀ x : E, τ x = τ' (algebraMap E (u.adicCompletion E) x) := by
  let τ' : u.adicCompletion E →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K) :=
    IsSepClosed.lift
  let φ : E →ₐ[K] SeparableClosure (v.adicCompletion K) :=
    (τ'.restrictScalars K).comp (IsScalarTower.toAlgHom K E (u.adicCompletion E))
  obtain ⟨τ, hτ⟩ := IsSepClosed.surjective_domRestrict_of_isSeparable (K := K)
    E (E := SeparableClosure K) (M := SeparableClosure (v.adicCompletion K)) φ
  exact ⟨τ', τ, fun x ↦ congrArg (fun ψ : E →ₐ[K] _ ↦ ψ x) hτ⟩

variable [IsGalois K E]

/-- Two embeddings of separable closures differ by an automorphism. -/
private theorem exists_comp_eq {L : Type} [Field L] [Algebra K L]
    (τ τ₀ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    ∃ ρ : AbsoluteGaloisGroup K, τ = τ₀.comp (ρ : SeparableClosure K →ₐ[K] SeparableClosure K) := by
  have hr (x : SeparableClosure K) : ∃ y, τ₀ y = τ x := by
    have hs : ((minpoly K x).map (algebraMap K (SeparableClosure K))).Splits :=
      Normal.splits inferInstance x
    have hx : τ x ∈ (minpoly K x).rootSet (SeparableClosure L) := by
      rw [Polynomial.mem_rootSet]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
    rw [← hs.image_rootSet τ₀] at hx
    exact ⟨_, hx.choose_spec.2⟩
  choose f hf using hr
  let φ : SeparableClosure K →ₐ[K] SeparableClosure K :=
    { toFun := f
      map_one' := τ₀.injective (by simp [hf])
      map_mul' := fun x y ↦ τ₀.injective (by simp [hf])
      map_zero' := τ₀.injective (by simp [hf])
      map_add' := fun x y ↦ τ₀.injective (by simp [hf])
      commutes' := fun c ↦ τ₀.injective (by simp [hf]) }
  refine ⟨AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ), ?_⟩
  exact AlgHom.ext fun x ↦ (hf x).symm

/-- The restriction to `E` of an element of a decomposition group above `v` stabilizes a place of
`E` above `v`. -/
theorem exists_place_of_absoluteGaloisGroupMap
    (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (h : AbsoluteGaloisGroup (v.adicCompletion K)) (σ : Gal(E/K))
    (hσ : ∀ x : E, absoluteGaloisGroupMap τ h x = σ x) :
    ∃ u : HeightOneSpectrum (𝓞 E), u.asIdeal.LiesOver v.asIdeal ∧
      σ ∈ MulAction.stabilizer Gal(E/K) u.asIdeal := by
  obtain ⟨Q, hQ, hQv⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  let u₀ : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : u₀.asIdeal.LiesOver v.asIdeal := hQv
  obtain ⟨τ', τ₀, hτ₀⟩ := exists_embedding (v := v) E u₀
  obtain ⟨ρ, rfl⟩ := exists_comp_eq τ τ₀
  let d := (HeightOneSpectrum.decompositionEquiv v u₀).symm (τ'.restrictNormalHom h)
  have hd (x : E) : absoluteGaloisGroupMap τ₀ h x = d.1 x := by
    apply τ₀.injective
    refine (absoluteGaloisGroupMap_commutes τ₀ h _).trans ?_
    change _ = τ₀ _
    rw [hτ₀, hτ₀, ← AlgHom.restrictNormalHom_commutes,
      ← decompositionHom_algebraMap (v := v) d x, ← coe_decompositionEquiv,
      MulEquiv.apply_symm_apply]
  let r : Gal(E/K) := AlgEquiv.restrictNormalHom E ρ
  have hr (x : E) : ((r x : E) : SeparableClosure K) = ρ x := ρ.restrictNormal_commutes E x
  have hσ' : σ = r⁻¹ * d.1 * r := by
    refine AlgEquiv.ext fun x ↦ Subtype.ext (ρ.injective ?_)
    rw [← hσ, absoluteGaloisGroupMap_comp, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hr, hd,
      ← hr, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.aut_inv,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hu : (r⁻¹ • u₀.asIdeal).LiesOver v.asIdeal := inferInstance
  have : (r⁻¹ • u₀.asIdeal).IsPrime := inferInstance
  refine ⟨⟨r⁻¹ • u₀.asIdeal, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩, hu, ?_⟩
  rw [MulAction.mem_stabilizer_iff, hσ', mul_smul, mul_smul, smul_inv_smul,
    MulAction.mem_stabilizer_iff.1 d.2]

end Place

section Artin

variable (F E : IntermediateField K (SeparableClosure K)) [NumberField F] [NumberField E]
  [Algebra F E] [IsScalarTower F E (SeparableClosure K)]

omit [NumberField K] [NumberField F] [NumberField E] in
private theorem coe_algebraMap_tower (c : F) :
    ((algebraMap F E c : E) : SeparableClosure K) = c :=
  (IsScalarTower.algebraMap_apply F E (SeparableClosure K) c).symm

omit [NumberField K] [NumberField F] [NumberField E] in
/-- The base field, `F` and `E` form a tower. -/
theorem isScalarTower_base : IsScalarTower K F E :=
  IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext
    (coe_algebraMap_tower F E (algebraMap K F c)).symm

/-- Vanishing of the local Artin symbols from the decomposition groups: if every element of a
decomposition group above `T` that fixes `F` fixes `E`, then the local Artin symbols of `E/F` at
the places above `T` vanish. -/
theorem localArtinAt_eq_one_of_decompositionSet [IsGalois F E]
    (h : ∀ g ∈ decompositionSet T, g ∈ F.fixingSubgroup → g ∈ E.fixingSubgroup)
    (w : HeightOneSpectrum (𝓞 F)) (hw : w.under (𝓞 K) ∈ T) (x : (w.adicCompletion F)ˣ) :
    localArtinAt F E w x = 1 := by
  obtain ⟨Q, hQ, hQw⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 E)))
  let u : HeightOneSpectrum (𝓞 E) := ⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : u.asIdeal.LiesOver w.asIdeal := hQw
  have hx : localArtinAt F E w x ∈ (localArtinAt F E w).range := ⟨x, rfl⟩
  rw [range_localArtinAt w u] at hx
  obtain ⟨σ, hσ, hσx⟩ := hx
  have := isScalarTower_base F E
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  obtain ⟨τ, hτ⟩ := AlgHom.exists_absoluteGaloisGroupMap_apply_eq_of_mem_stabilizer
    (F := F) E.val (v := w.under (𝓞 K)) (u := w) u
  obtain ⟨g, hg⟩ := hτ σ hσ
  have h1 : absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup := by
    refine h _ ⟨_, hw, τ, g, rfl⟩ ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_)
    have := hg (algebraMap F E ⟨y, hy⟩)
    rw [σ.commutes] at this
    rwa [show E.val (algebraMap F E ⟨y, hy⟩) = y from coe_algebraMap_tower F E ⟨y, hy⟩] at this
  have : σ = 1 := by
    refine AlgEquiv.ext fun y ↦ Subtype.ext ?_
    exact (hg y).symm.trans ((IntermediateField.mem_fixingSubgroup_iff _ _).1 h1 y y.2)
  rw [← hσx, this, map_one]

/-- If `E/F` is abelian, `E/K` is Galois and the local Artin symbols of `E/F` at the places above
`T` vanish, then every element of a decomposition group above `T` that fixes `F` fixes `E`. -/
theorem mem_fixingSubgroup_of_localArtinAt [IsGalois K E] [IsAbelianGalois F E]
    (h : ∀ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) ∈ T → ∀ x : (w.adicCompletion F)ˣ,
      localArtinAt F E w x = 1)
    {g : AbsoluteGaloisGroup K} (hg : g ∈ decompositionSet T) (hgF : g ∈ F.fixingSubgroup) :
    g ∈ E.fixingSubgroup := by
  have := isScalarTower_base F E
  have : IsScalarTower (𝓞 K) (𝓞 F) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply RingOfIntegers.coe_injective
    exact IsScalarTower.algebraMap_apply K F E c
  obtain ⟨v, hv, τ, t, rfl⟩ := hg
  let σ : Gal(E/K) := AlgEquiv.restrictNormalHom E (absoluteGaloisGroupMap τ t)
  have hσ (x : E) : absoluteGaloisGroupMap τ t x = σ x :=
    (AlgEquiv.restrictNormal_commutes _ E x).symm
  obtain ⟨u, huv, hu⟩ := exists_place_of_absoluteGaloisGroupMap E τ t σ hσ
  let σF : Gal(E/F) :=
    { σ.toRingEquiv with
      commutes' := fun c ↦ Subtype.ext <| (hσ _).symm.trans <| by
        rw [coe_algebraMap_tower]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgF c c.2 }
  let w := u.under (𝓞 F)
  have : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hmem : Abelianization.of σF ∈ (localArtinAt F E w).range := by
    rw [range_localArtinAt w u]
    exact ⟨σF, hu, rfl⟩
  obtain ⟨x, hx⟩ := hmem
  have hw : w.under (𝓞 K) = v := by
    ext1
    rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, Ideal.under_under]
    exact huv.over.symm
  rw [h w (hw ▸ hv)] at hx
  have h1 : σF ∈ commutator Gal(E/F) := by
    rw [← Abelianization.ker_of]
    exact hx.symm
  rw [show commutator Gal(E/F) = ⊥ from commutator_eq_bot _, Subgroup.mem_bot] at h1
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_
  exact (hσ ⟨y, hy⟩).trans (congrArg (fun s : Gal(E/F) ↦ ((s ⟨y, hy⟩ : E) : SeparableClosure K)) h1)

end Artin

end SectionConjecture.Standard
