import SectionConjecture.Standard.IdeleClassFormation.UnitComparison
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.IdeleLocalization
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.LocalArtin.FinitePlace

/-!
# The decomposition groups above a finite set of primes

Let `K` be a number field and `T` a set of finite places of `K`. The elements of the decomposition
groups of `Gal(Kˢ/K)` at the places above `T` are the images of the local Galois groups `G_{K_v}`,
`v ∈ T`, under all embeddings `Kˢ → K_vˢ` (`decompositionSet`). This file relates them to the local
Artin symbols of a finite extension `E/F` with `E/K` Galois: if such an element fixes `F`, then its
class in `Gal(E/F)^ab` is a local Artin symbol at a place of `F` above `T`
(`exists_localArtinAt_eq`).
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

/-- Let `E/K` be Galois. If an element of a decomposition group above `T` acts on `E` as
`σ ∈ Gal(E/F)`, then the class of `σ` in `Gal(E/F)^ab` is a local Artin symbol of `E/F` at a place
of `F` above `T`. -/
theorem exists_localArtinAt_eq [IsGalois K E] [IsGalois F E] {g : AbsoluteGaloisGroup K}
    (hg : g ∈ decompositionSet T) (σ : Gal(E/F)) (hσ : ∀ x : E, g x = σ x) :
    ∃ w : HeightOneSpectrum (𝓞 F), w.under (𝓞 K) ∈ T ∧
      ∃ x : (w.adicCompletion F)ˣ, localArtinAt F E w x = Abelianization.of σ := by
  have := isScalarTower_base F E
  have : IsScalarTower (𝓞 K) (𝓞 F) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    apply RingOfIntegers.coe_injective
    exact IsScalarTower.algebraMap_apply K F E c
  obtain ⟨v, hv, τ, t, rfl⟩ := hg
  obtain ⟨u, huv, hu⟩ := exists_place_of_absoluteGaloisGroupMap E τ t (σ.restrictScalars K) hσ
  let w := u.under (𝓞 F)
  have : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  have hw : w.under (𝓞 K) = v := by
    ext1
    rw [HeightOneSpectrum.under_asIdeal, HeightOneSpectrum.under_asIdeal, Ideal.under_under]
    exact huv.over.symm
  refine ⟨w, hw ▸ hv, ?_⟩
  change _ ∈ (localArtinAt F E w).range
  rw [range_localArtinAt w u]
  exact ⟨σ, hu, rfl⟩

end Artin

end SectionConjecture.Standard
