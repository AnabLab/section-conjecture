import SectionConjecture.PartI.HermiteMinkowski

/-! # Choices of complex conjugation in the global Euler formula of §5 -/

namespace SectionConjecture.Standard

open NumberField.InfinitePlace

variable (K Kb : Type) [Field K] [Field Kb] [Algebra K Kb]

section Existence

variable [IsAlgClosure K Kb]

private theorem exists_complex_conjugation_at_real_place
    (v : NumberField.InfinitePlace K) (hv : v.IsReal) :
    ∃ (g : Gal(Kb/K)) (ψ : Kb →+* ℂ), ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (g x) = starRingEnd ℂ (ψ x) := by
  let : Algebra K ℂ := v.embedding.toAlgebra
  let ψ : Kb →ₐ[K] ℂ := IsAlgClosed.lift
  let : Algebra Kb ℂ := ψ.toRingHom.toAlgebra
  have : IsScalarTower K Kb ℂ := IsScalarTower.of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let j : Kb →ₐ[K] ℂ :=
    { toRingHom := (starRingEnd ℂ).comp ψ.toRingHom
      commutes' := fun x ↦ by
        change starRingEnd ℂ (ψ (algebraMap K Kb x)) = algebraMap K ℂ x
        rw [ψ.commutes]
        exact DFunLike.congr_fun (conjugate_embedding_eq_of_isReal hv) x }
  let e := Normal.algHomEquivAut (E := Kb) K ℂ
  refine ⟨e j, ψ.toRingHom, RingHom.ext fun x ↦ ψ.commutes x, fun x ↦ ?_⟩
  exact DFunLike.congr_fun (e.symm_apply_apply j) x

/-- At each real place, complex conjugation of an extending embedding lifts to an
automorphism of the algebraic closure. At a complex place we use the identity. -/
theorem exists_archimedean_conjugations :
    ∃ c : NumberField.InfinitePlace K → Gal(Kb/K),
      ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
        ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1) := by
  have h (v : NumberField.InfinitePlace K) : ∃ g : Gal(Kb/K),
      (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
        ∀ x, ψ (g x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → g = 1) := by
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨g, ψ, hψ, hg⟩ := exists_complex_conjugation_at_real_place K Kb v hv
      exact ⟨g, fun _ ↦ ⟨ψ, hψ, hg⟩, fun hv' ↦ (not_isReal_iff_isComplex.mpr hv' hv).elim⟩
    · exact ⟨1, fun hv' ↦ (not_isReal_iff_isComplex.mpr hv hv').elim, fun _ ↦ rfl⟩
  choose c hc using h
  exact ⟨c, hc⟩

end Existence

variable {K Kb}

/-- The designated automorphism at an infinite place has square one. -/
theorem archimedean_conjugation_sq (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1))
    (v : NumberField.InfinitePlace K) : c v ^ 2 = 1 := by
  rcases v.isReal_or_isComplex with hv | hv
  · obtain ⟨ψ, _, hψ⟩ := (hc v).1 hv
    rw [pow_two]
    ext x
    apply ψ.injective
    change ψ (c v (c v x)) = ψ x
    rw [hψ, hψ]
    exact star_star _
  · rw [(hc v).2 hv, one_pow]

end SectionConjecture.Standard
