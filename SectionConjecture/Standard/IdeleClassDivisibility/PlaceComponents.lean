import SectionConjecture.Standard.IdeleClassDivisibility.NormDecomposition
import SectionConjecture.Standard.IdeleClassDivisibility.SplitHilbertField
import SectionConjecture.Standard.IdeleClassDivisibility.LocalNorm
import SectionConjecture.Standard.IdeleClassFormation.RayLayer

/-!
# Components of idèles at a place whose decomposition group is everything

Auxiliary results on the components of an idèle of `K` along an embedding `τ : Kˢ → K_vˢ`
(`ideleCoeffComponent_ideleExtension`) and on lifting `Gal(K(ε)/K)` to the decomposition
group (`exists_lift_of_apply_ne`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension

variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
  (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))

/-- **The component of an idèle of `K` along any embedding** `τ : Kˢ → K_vˢ` is its component at
`v`. -/
theorem ideleCoeffComponent_ideleExtension (L : IntermediateField K (SeparableClosure K))
    [NumberField L] [IsGalois K L] (j : IdeleGroup (𝓞 K) K) :
    ideleCoeffComponent τ (ideleCoeffOfIntermediateField K L (.ofMul (ideleExtension K L j))) =
      .ofMul (Units.map (algebraMap (v.adicCompletion K)
        (SeparableClosure (v.adicCompletion K))).toMonoidHom (v.ideleFiniteCoord j)) := by
  obtain ⟨w, hw⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) v
  have : w.asIdeal.LiesOver v.asIdeal := by
    rw [← hw]
    infer_instance
  obtain ⟨i, τ₀, h⟩ := exists_ideleCoeffComponent_ideleCoeffOfIntermediateField_eq
    (E := L) (v := v) w
  obtain ⟨g, rfl⟩ := τ₀.exists_comp_eq_of_normal τ
  rw [ideleCoeffComponent_comp, smul_ideleCoeff_ideleExtension]
  apply Additive.toMul.injective
  refine (h _).trans (Units.ext ?_)
  subst hw
  change i (w.ideleFiniteCoord (ideleExtension K L j) : w.adicCompletion L) = _
  rw [ideleFiniteCoord_ideleExtension]
  exact i.commutes _

/-- If `Gal(L/K)` has prime order for `L = K(ε)` and some element of the decomposition group of `τ`
moves `ε`, then all elements of `Gal(L/K)` lift to the decomposition group. -/
theorem exists_lift_of_apply_ne {ε : SeparableClosure K} [FiniteDimensional K K⟮ε⟯]
    [IsGalois K K⟮ε⟯] {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card Gal(K⟮ε⟯/K) = p)
    {h : AbsoluteGaloisGroup (v.adicCompletion K)} (hh : h (τ ε) ≠ τ ε) (σ : Gal(K⟮ε⟯/K)) :
    ∃ g : AbsoluteGaloisGroup (v.adicCompletion K),
      ∀ x : K⟮ε⟯, absoluteGaloisGroupMap τ g x = σ x := by
  let r : AbsoluteGaloisGroup (v.adicCompletion K) →* Gal(K⟮ε⟯/K) :=
    (AlgEquiv.restrictNormalHom K⟮ε⟯).comp (absoluteGaloisGroupMap τ).toMonoidHom
  have hr : r h ≠ 1 := by
    intro h1
    have h2 := (absoluteGaloisGroupMap τ h).restrictNormal_commutes K⟮ε⟯ (AdjoinSimple.gen K ε)
    have h3 : (absoluteGaloisGroupMap τ h).restrictNormal K⟮ε⟯ = 1 := h1
    rw [h3] at h2
    exact hh ((absoluteGaloisGroupMap_commutes τ h ε).symm.trans (congrArg τ h2.symm))
  obtain ⟨n, hn⟩ : σ ∈ Subgroup.zpowers (r h) := mem_zpowers_of_prime_card hcard hr
  refine ⟨h ^ n, fun x ↦ ?_⟩
  have h1 : r (h ^ n) = σ := by rw [map_zpow]; exact hn
  rw [← h1]
  exact ((absoluteGaloisGroupMap τ (h ^ n)).restrictNormal_commutes K⟮ε⟯ x).symm

/-- A finite extension fixed by the inertia groups outside `S` has a `splitHilbertField` with the
same property. -/
theorem ramKernel_le_fixingSubgroup_splitHilbertField (S : Finset ℕ)
    (T : Set (HeightOneSpectrum (𝓞 K))) (L : IntermediateField K (SeparableClosure K))
    [NumberField L] (hL : ramKernel K (SeparableClosure K) S ≤ L.fixingSubgroup) :
    ramKernel K (SeparableClosure K) S ≤ (splitHilbertField T L).fixingSubgroup := by
  refine (ramKernel_le_fixingSubgroup_rayClassFieldOver S L (Modulus.one L) hL ?_).trans
    (IntermediateField.fixingSubgroup_antitone (splitHilbertField_le T L))
  rw [Modulus.support_one]
  exact fun _ h ↦ absurd h (by simp)

/-- Every value of the valuation of `K_v` is taken on `K`. -/
theorem exists_valuation_eq_adicCompletion (z : (v.adicCompletion K)ˣ) :
    ∃ c : Kˣ, v.valuation K (c : K) = Valued.v (z : v.adicCompletion K) := by
  obtain ⟨c, hc⟩ := v.valuation_surjective K (Valued.v (z : v.adicCompletion K))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at hc
    exact z.ne_zero hc
  exact ⟨Units.mk0 c hc0, hc⟩

end SectionConjecture.Standard
