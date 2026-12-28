import SectionConjecture.Standard.IdeleClassDivisibility.DecompositionSet
import SectionConjecture.Standard.IdeleClassFormation.Principalization
import SectionConjecture.Standard.IdeleClassFormation.UnitComparison
import SectionConjecture.Standard.SUnitsDivisible

/-!
# Decomposing an idèle whose class is a norm

Let `L/K` be a finite Galois extension of number fields inside `Kˢ`, and let `j` be an idèle of `K`
whose class is the norm of a class `c` of `L`. If `c` becomes the class of an idèle `s` over a
larger Galois extension `E` of `K`, then `j = ∑_σ d_σ s + (α)` for representatives `d_σ ∈ G_K` of
`Gal(L/K)` and a principal idèle `(α)` (`exists_sum_smul_eq`). If the representatives are chosen in
a subgroup `D` with `D ∩ Gal(Kˢ/L) ⊆ Gal(Kˢ/E)`, then `α ∈ E` is fixed by `D`
(`smul_eq_of_sum_smul_eq`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

variable {K : Type} [Field K] [NumberField K]
  {L E : IntermediateField K (SeparableClosure K)} [NumberField L] [NumberField E]
  [IsGalois K L]

/-- An idèle of `K`, read in the idèles of `Kˢ` through `L`, is fixed by `G_K`. -/
theorem smul_ideleCoeff_ideleExtension (g : AbsoluteGaloisGroup K) (j : IdeleGroup (𝓞 K) K) :
    g • ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) =
      ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) := by
  rw [smul_ideleCoeffOfIntermediateField_of_normal]
  refine congrArg _ (congrArg Additive.ofMul (Units.ext ?_))
  exact adeleGaloisAction_adeleExtension (K := K) (L := L) (g.restrictNormal L)
    (j : AdeleRing (𝓞 K) K)

/-- If the class of an idèle `j` of `K` is the norm of a class `c` of `L`, and `c` is represented
over `E` by the idèle `s`, then `j` is the sum of the conjugates of `s` under representatives of
`Gal(L/K)`, up to a principal idèle. -/
theorem exists_sum_smul_eq [Algebra L E] [IsScalarTower L E (SeparableClosure K)]
    (j : IdeleGroup (𝓞 K) K) (c : IdeleClassGroup (𝓞 L) L)
    (hc : ideleClassNormMap K L c = (j : IdeleClassGroup (𝓞 K) K)) (s : IdeleGroup (𝓞 E) E)
    (hs : (s : IdeleClassGroup (𝓞 E) E) = ideleClassExtension L E c)
    (d : Gal(L/K) → AbsoluteGaloisGroup K) (hd : ∀ σ (x : L), d σ x = σ x) :
    ∃ α : UnitsCoeff K,
      ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) =
        ∑ σ, d σ • ideleCoeffOfIntermediateField K E (.ofMul s) + principalIdele K α := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  have h1 : ideleClassMk K (ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j))) =
      ideleClassMk K (ideleCoeffOfIntermediateField K L
        (.ofMul (∏ σ : Gal(L/K), Units.map (adeleGaloisAction K L σ) a))) := by
    refine ideleClassMk_eq_of_mk_eq L ?_
    rw [← ideleExtension_ideleNormMap, ← ideleClassExtension_mk, ← ideleClassExtension_mk, ← hc,
      ideleClassNormMap_mk]
  have h2 : ideleClassMk K (ideleCoeffOfIntermediateField K E (.ofMul s)) =
      ideleClassMk K (ideleCoeffOfIntermediateField K L (.ofMul a)) := by
    refine (ideleClassMk_eq_of_mk_eq E (hs.trans (ideleClassExtension_mk L E a))).trans ?_
    rw [ideleCoeffOfIntermediateField_ideleExtension]
  have h3 (σ : Gal(L/K)) : ideleClassMk K (d σ • ideleCoeffOfIntermediateField K E (.ofMul s)) =
      ideleClassMk K (ideleCoeffOfIntermediateField K L
        (.ofMul (Units.map (adeleGaloisAction K L σ) a))) := by
    have hσ : (d σ).restrictNormal L = σ := AlgEquiv.ext fun x ↦ Subtype.ext <|
      ((d σ).restrictNormal_commutes L x).trans (hd σ x)
    have h4 := smul_ideleCoeffOfIntermediateField_of_normal (E := L) (d σ) a
    rw [hσ] at h4
    exact ((ideleClassMk K).map_smul (d σ) _).trans <| (congrArg (d σ • ·) h2).trans <|
      ((ideleClassMk K).map_smul (d σ) _).symm.trans (congrArg _ h4)
  have h5 : ideleClassMk K (∑ σ, d σ • ideleCoeffOfIntermediateField K E (.ofMul s)) =
      ideleClassMk K (ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j))) := by
    rw [h1, ofMul_prod, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ h3 σ
  obtain ⟨α, hα⟩ := ideleClassMk_eq_zero_iff.1 (show ideleClassMk K
    (ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) -
      ∑ σ, d σ • ideleCoeffOfIntermediateField K E (.ofMul s)) = 0 by
        rw [map_sub, h5, sub_self])
  exact ⟨α, by rw [hα, add_sub_cancel]⟩

omit [NumberField K] [NumberField L] in
/-- Suppose the representatives `d σ` lie in a subgroup `D` whose elements that fix `L` also fix
`x`. Then the sum of the `d σ • x` is fixed by `D`. -/
theorem smul_sum_smul_eq [FiniteDimensional K L] {M : Type} [AddCommGroup M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] (D : Subgroup (AbsoluteGaloisGroup K)) (x : M)
    (hx : ∀ g ∈ D, g ∈ L.fixingSubgroup → g • x = x)
    (d : Gal(L/K) → AbsoluteGaloisGroup K) (hd : ∀ σ (x : L), d σ x = σ x) (hdD : ∀ σ, d σ ∈ D)
    {g : AbsoluteGaloisGroup K} (hg : g ∈ D) : g • ∑ σ, d σ • x = ∑ σ, d σ • x := by
  let ρ : Gal(L/K) := g.restrictNormal L
  have hρ (y : L) : g y = ρ y := (g.restrictNormal_commutes L y).symm
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun σ ↦ ?_
  have h1 : (d (ρ * σ))⁻¹ * (g * d σ) ∈ L.fixingSubgroup := by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy ↦ ?_
    have h2 : g (d σ y) = d (ρ * σ) y := by
      rw [hd σ ⟨y, hy⟩, hρ, hd (ρ * σ) ⟨y, hy⟩]
      rfl
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2]
    exact (d (ρ * σ)).symm_apply_apply y
  have h3 := hx _ (mul_mem (inv_mem (hdD _)) (mul_mem hg (hdD σ))) h1
  rw [mul_smul, inv_smul_eq_iff, mul_smul] at h3
  exact h3

omit [NumberField K] [NumberField E] [NumberField L] [IsGalois K L] in
/-- If `x` is fixed by the normal subgroup `Gal(Kˢ/E)`, then so are its conjugates. -/
theorem smul_sum_smul_eq_of_mem_fixingSubgroup [FiniteDimensional K L] [IsGalois K E] {M : Type}
    [AddCommGroup M] [DistribMulAction (AbsoluteGaloisGroup K) M] (x : M)
    (hx : ∀ g ∈ E.fixingSubgroup, g • x = x) (d : Gal(L/K) → AbsoluteGaloisGroup K)
    {g : AbsoluteGaloisGroup K} (hg : g ∈ E.fixingSubgroup) :
    g • ∑ σ, d σ • x = ∑ σ, d σ • x := by
  have hn : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h := hx _ (hn.conj_mem g hg (d σ)⁻¹)
  rwa [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff] at h

/-- The principal part of the decomposition of `exists_sum_smul_eq` has the symmetries of the other
two terms. -/
theorem smul_eq_of_sum_smul_eq {j : IdeleGroup (𝓞 K) K} {x : ClassFieldTheory.IdeleCoeff K}
    {α : UnitsCoeff K}
    (h : ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) =
      x + principalIdele K α) {g : AbsoluteGaloisGroup K} (hg : g • x = x) : g • α = α := by
  apply principalIdele_injective
  have h1 := smul_ideleCoeff_ideleExtension (L := L) g j
  rw [h, smul_add, hg, ← map_smul] at h1
  exact add_left_cancel h1

variable (S : Finset ℕ)

omit [IsGalois K L] in
/-- If, in the decomposition of `exists_sum_smul_eq`, the idèles `j` and `s` are units outside `S`
and `α` is fixed by `Gal(Kˢ/E)`, then `α` is an `S`-unit. -/
theorem mem_sUnits_of_sum_smul_eq [IsGalois K E] [Algebra L E]
    [IsScalarTower L E (SeparableClosure K)]
    {j : IdeleGroup (𝓞 K) K} (hj : j ∈ sIdeles K (placesAboveS K S)) {s : IdeleGroup (𝓞 E) E}
    (hs : s ∈ sIdeles E (placesAboveS K S)) (d : Gal(L/K) → AbsoluteGaloisGroup K)
    {α : UnitsCoeff K}
    (h : ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j)) =
      ∑ σ, d σ • ideleCoeffOfIntermediateField K E (.ofMul s) + principalIdele K α)
    (hα : ∀ g ∈ E.fixingSubgroup, g • α = α) :
    α.toMul ∈ sUnits (SeparableClosure K) S := by
  have : IsScalarTower K L E := isScalarTower_base L E
  have hαE : ((α.toMul : (SeparableClosure K)ˣ) : SeparableClosure K) ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
    exact fun g hg ↦ congrArg (fun β : UnitsCoeff K ↦
      ((β.toMul : (SeparableClosure K)ˣ) : SeparableClosure K)) (hα g hg)
  let u : Eˣ := Units.mk0 ⟨_, hαE⟩ fun h0 ↦ α.toMul.ne_zero (congrArg Subtype.val h0)
  have hu : Units.map (algebraMap E (SeparableClosure K)).toMonoidHom u = α.toMul :=
    Units.ext rfl
  let r (σ : Gal(L/K)) : IdeleGroup (𝓞 E) E :=
    Units.map (adeleGaloisAction K E ((d σ).restrictNormal E)) s
  have hr (σ : Gal(L/K)) : r σ ∈ sIdeles E (placesAboveS K S) :=
    smul_mem_sIdeles ((d σ).restrictNormal E) hs
  have h1 : ideleExtension L E (ideleExtension K L j) =
      (∏ σ, r σ) * IdeleGroup.unitEmbedding (𝓞 E) E u := by
    apply Additive.ofMul.injective
    apply ideleCoeffOfIntermediateField_injective (K := K) (E := E)
    rw [ideleCoeffOfIntermediateField_ideleExtension, h, ofMul_mul, map_add, ofMul_prod, map_sum,
      ← principalIdele_ofMul_map_algebraMap, hu]
    refine congrArg₂ _ (Finset.sum_congr rfl fun σ _ ↦ ?_) rfl
    exact smul_ideleCoeffOfIntermediateField_of_normal _ _
  have h2 : IdeleGroup.unitEmbedding (𝓞 E) E u ∈ sIdeles E (placesAboveS K S) := by
    rw [← inv_mul_eq_iff_eq_mul.2 h1]
    exact mul_mem (inv_mem (prod_mem fun σ _ ↦ hr σ))
      (ideleExtension_mem_sIdeles (ideleExtension_mem_sIdeles hj))
  rw [unitEmbedding_mem_sIdeles_iff, primesAbove_placesAboveS, ← mem_sUnits_iff_mem_unit,
    ← map_mem_sUnits_iff (E := SeparableClosure K)] at h2
  rwa [← hu]

end SectionConjecture.Standard
