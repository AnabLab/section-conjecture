import SectionConjecture.Standard.IdeleClassDivisibility.OrthogonalIdele
import SectionConjecture.Standard.IdeleClassDivisibility.PlaceComponents

/-!
# The component of an idèle norm at a place of full decomposition

Let `L = K(ε)` be a finite Galois extension unramified outside `S`, let `v` be a place above `S` and
let `j` be an idèle of `K`, a unit outside `S`, whose class is a norm from `L`. If the decomposition
group at `v` is all of `Gal(L/K)`, then `j_v` is a product of a norm from `K_v(ε)` and an element of
`localPowers S p τ` (`exists_eq_mul_of_mem_range_norm`). The proof uses the principal ideal theorem
in the split Hilbert class field of `L` and the divisibility of the `S`-units of `K_S`.
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {p : ℕ} [hp : Fact p.Prime]
  {v : HeightOneSpectrum (𝓞 K)}
  (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- An `S`-unit `α` of `K_S` whose image under `τ` is `b ∈ K_v` gives an element of
`localPowers S p τ`. -/
theorem mem_localPowers_of_mem_sUnits (hpS : p ∈ S) {α : UnitsCoeff K}
    (hα : α.toMul ∈ sUnits (SeparableClosure K) S)
    (hfix : ∀ g ∈ ramKernel K (SeparableClosure K) S, g • α = α) {b : (v.adicCompletion K)ˣ}
    (hb : algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) b =
      τ ((α.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) :
    b ∈ localPowers S p τ := by
  let a : FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
      (SUnitCoeff (SeparableClosure K) S) :=
    ⟨.ofMul ⟨α.toMul, hα⟩, fun g ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
      congrArg (fun β : UnitsCoeff K ↦ ((β.toMul : (SeparableClosure K)ˣ) : SeparableClosure K))
        (hfix g g.2)⟩
  obtain ⟨y, hy⟩ := exists_nsmul_eq_of_unitsS K (SeparableClosure K) S (n := p)
    (fun q hq hqp ↦ (Nat.prime_dvd_prime_iff_eq hq hp.out).1 hqp ▸ hpS) a
  let β : (SeparableClosure K)ˣ := ((y.1.toMul : sUnits (SeparableClosure K) S) : _ˣ)
  have hβ : β ^ p = α.toMul :=
    congrArg (fun c : FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
      (SUnitCoeff (SeparableClosure K) S) ↦
        ((c.1.toMul : sUnits (SeparableClosure K) S) : (SeparableClosure K)ˣ)) hy
  refine ⟨β, fun g hg ↦ ?_, 1, ?_⟩
  · exact congrArg (fun c : SUnitCoeff (SeparableClosure K) S ↦
      (((c.toMul : sUnits (SeparableClosure K) S) : (SeparableClosure K)ˣ) : SeparableClosure K))
        (y.2 ⟨g, hg⟩)
  · rw [hb, ← hβ]
    simp

/-- If the class of an idèle `j`, a unit outside `S`, is a norm from `L = K(ε)` and every element of
`Gal(L/K)` lifts to the decomposition group of `τ`, then the component of `j` at `v` is the product
of a norm from `K_v(τ ε)` and an element of `localPowers S p τ`. -/
theorem exists_eq_mul_of_mem_range_norm (hpS : p ∈ S) (hv : v ∈ placesAboveS K S)
    {ε : SeparableClosure K} [NumberField K⟮ε⟯] [IsGalois K K⟮ε⟯]
    [FiniteDimensional (v.adicCompletion K) (v.adicCompletion K)⟮τ ε⟯]
    (hL : ramKernel K (SeparableClosure K) S ≤ K⟮ε⟯.fixingSubgroup)
    (hlift : ∀ σ : Gal(K⟮ε⟯/K), ∃ g : AbsoluteGaloisGroup (v.adicCompletion K),
      ∀ x : K⟮ε⟯, absoluteGaloisGroupMap τ g x = σ x)
    {j : IdeleGroup (𝓞 K) K} (hj : j ∈ sIdeles K (placesAboveS K S))
    (hjn : (j : IdeleClassGroup (𝓞 K) K) ∈ (ideleClassNormMap K K⟮ε⟯ :
      IdeleClassGroup (𝓞 K⟮ε⟯) K⟮ε⟯ →* IdeleClassGroup (𝓞 K) K).range) :
    ∃ y ∈ normGroup (v.adicCompletion K) (v.adicCompletion K)⟮τ ε⟯, ∃ b ∈ localPowers S p τ,
      v.ideleFiniteCoord j = y * b := by
  obtain ⟨c, hc⟩ := hjn
  obtain ⟨E, hE⟩ : ∃ E, E = splitHilbertField (placesAboveS K S) K⟮ε⟯ := ⟨_, rfl⟩
  have hNE : NumberField E := by
    subst hE
    infer_instance
  have hGE : IsGalois K E := by
    subst hE
    infer_instance
  have hLE : K⟮ε⟯ ≤ E := hE ▸ le_splitHilbertField _ _
  have hSE : ramKernel K (SeparableClosure K) S ≤ E.fixingSubgroup := by
    subst hE
    exact ramKernel_le_fixingSubgroup_splitHilbertField S _ _ hL
  have hDE (g : AbsoluteGaloisGroup (v.adicCompletion K))
      (hg : absoluteGaloisGroupMap τ g ∈ K⟮ε⟯.fixingSubgroup) :
      absoluteGaloisGroupMap τ g ∈ E.fixingSubgroup := by
    subst hE
    exact mem_fixingSubgroup_splitHilbertField _ _ ⟨v, hv, τ, g, rfl⟩ hg
  let _ : Algebra K⟮ε⟯ E := (IntermediateField.inclusion hLE).toRingHom.toAlgebra
  have : IsScalarTower K⟮ε⟯ E (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨s, hs, hsc⟩ := exists_sIdeles_ideleClassExtension (placesAboveS K S) K⟮ε⟯ hE c
  choose g hg using hlift
  let d (σ : Gal(K⟮ε⟯/K)) : AbsoluteGaloisGroup K := absoluteGaloisGroupMap τ (g σ)
  obtain ⟨α, hα⟩ := exists_sum_smul_eq j c hc s hsc d hg
  let x := ideleCoeffOfIntermediateField K E (.ofMul s)
  have hxE (h : AbsoluteGaloisGroup K) (hh : h ∈ E.fixingSubgroup) : h • x = x :=
    smul_ideleCoeffOfIntermediateField_of_mem_fixingSubgroup hh s
  have hαE (h : AbsoluteGaloisGroup K) (hh : h ∈ E.fixingSubgroup) : h • α = α :=
    smul_eq_of_sum_smul_eq hα (smul_sum_smul_eq_of_mem_fixingSubgroup (E := E) x hxE d hh)
  have hαD (h : AbsoluteGaloisGroup (v.adicCompletion K)) :
      absoluteGaloisGroupMap τ h • α = α := by
    refine smul_eq_of_sum_smul_eq hα (smul_sum_smul_eq
      (absoluteGaloisGroupMap τ).toMonoidHom.range x ?_ d hg (fun σ ↦ ⟨g σ, rfl⟩) ⟨h, rfl⟩)
    rintro _ ⟨h', rfl⟩ hh'
    exact hxE _ (hDE h' hh')
  have hαS := mem_sUnits_of_sum_smul_eq S hj hs d hα hαE
  -- the image of `α` in `K_v`
  obtain ⟨b, hb⟩ : ∃ b : (v.adicCompletion K)ˣ,
      algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) b =
        τ ((α.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) := by
    have h1 : τ ((α.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈
        (⊥ : IntermediateField (v.adicCompletion K) (SeparableClosure (v.adicCompletion K))) := by
      rw [← InfiniteGalois.fixedField_bot, IntermediateField.mem_fixedField_iff]
      intro h _
      rw [← absoluteGaloisGroupMap_commutes]
      exact congrArg (fun β : UnitsCoeff K ↦
        τ ((β.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) (hαD h)
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 h1
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, map_eq_zero] at hb
      exact α.toMul.ne_zero hb
    exact ⟨Units.mk0 b hb0, hb⟩
  have hbB := mem_localPowers_of_mem_sUnits τ hpS hαS (fun h hh ↦ hαE h (hSE hh)) hb
  -- the component at `v`
  obtain ⟨y, hy, hyt⟩ := exists_mem_normGroup_sum_smul τ ε g hg (ideleCoeffComponent τ x)
    fun h hh ↦ by rw [← ideleCoeffComponent_smul, hxE _ (hDE h hh)]
  refine ⟨y, hy, b, hbB, ?_⟩
  have h1 := congrArg (ideleCoeffComponent τ) hα
  rw [ideleCoeffComponent_ideleExtension, map_add, map_sum, ideleCoeffComponent_principalIdele]
    at h1
  have h2 : ∑ σ, ideleCoeffComponent τ (d σ • x) =
      ∑ σ, g σ • ideleCoeffComponent τ x :=
    Finset.sum_congr rfl fun σ _ ↦ ideleCoeffComponent_smul τ (g σ) x
  have h3 := h1.trans (congrArg (· + unitsCoeffBaseChange τ α) (h2.trans hyt))
  have h4 := congrArg (fun β : UnitsCoeff (v.adicCompletion K) ↦
    ((β.toMul : (SeparableClosure (v.adicCompletion K))ˣ) :
      SeparableClosure (v.adicCompletion K))) h3
  apply Units.ext
  apply (algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K))).injective
  rw [Units.val_mul, map_mul, hb]
  exact h4

end SectionConjecture.Standard
