import SectionConjecture.Standard.IdeleClassDivisibility.TwoPlaces
import SectionConjecture.Standard.IdeleClassDivisibility.EmbeddingPlace
import SectionConjecture.Standard.IdeleClassFormation.GaloisClosure

/-!
# Local `p`-th roots at one of two embeddings

The theorem `localPowers_eq_top_or` on two places of a number field `K` above `S`, in terms of two
embeddings `ι₁, ι₂ : K̄ → ℚ̄_p` (`localRoots_or`): if they define different places of `K`, then for
one of them every nonzero element of `ℚ_p(ι(K))` has a `p`-th root in `ℚ_p(ι(K_S))`
(`LocalRoots`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField IntermediateField PartI TauCeti

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] (S : Finset ℕ) (p : ℕ) [hp : Fact p.Prime]

/-- Every nonzero element of `ℚ_p(ι(K))` is of the form `(ι(β) z)^p` with `β ∈ K_S` and
`z ∈ ℚ_p(ι(K))`. -/
def LocalRoots (ι : Kb →+* AlgebraicClosure ℚ_[p]) : Prop :=
  ∀ x ∈ adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K Kb))), x ≠ 0 →
    ∃ β : Kb, (∀ g ∈ ramKernel K Kb S, g β = β) ∧
      ∃ z ∈ adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K Kb))), (ι β * z) ^ p = x

omit hp in
/-- The field generated over `F` by the image of a number field in an algebraic extension of `F` is
finite over `F`. -/
theorem finiteDimensional_adjoin_range {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] (σ : K →+* Ω) : FiniteDimensional F (adjoin F (Set.range σ)) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let M : IntermediateField ℚ K := (F⟮σ α⟯.toSubfield.comap σ).toIntermediateField fun r ↦ by
    change σ (algebraMap ℚ K r) ∈ F⟮σ α⟯
    rw [eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem _ r
  have hM : M = ⊤ := by
    rw [← top_le_iff, ← hα, adjoin_le_iff]
    rintro _ rfl
    exact mem_adjoin_simple_self F (σ _)
  have h : adjoin F (Set.range σ) ≤ F⟮σ α⟯ := by
    rw [adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact (hM ▸ mem_top : x ∈ M)
  have : FiniteDimensional F F⟮σ α⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact FiniteDimensional.of_injective (inclusion h).toLinearMap (inclusion h).injective

instance isUltrametricDist_algebraicClosure : IsUltrametricDist (PadicAlgCl p) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (PadicAlgCl.isNonarchimedean p)

variable {Kb} {p}

/-- The place of `K` defined by an embedding `ι : K̄ → ℚ̄_p`, together with a `K`-embedding `τ` of the
separable closures: if `localPowers S p τ` is everything, then `ι` satisfies `LocalRoots`. -/
theorem exists_place_localRoots (hpS : p ∈ S) (ι : Kb →+* AlgebraicClosure ℚ_[p]) :
    ∃ v ∈ placesAboveS K S,
      (∀ a : 𝓞 K, a ∈ v.asIdeal ↔ ‖(ι (algebraMap K Kb a) : PadicAlgCl p)‖ < 1) ∧
      ∃ τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K),
        localPowers S p τ = ⊤ → LocalRoots K Kb S p ι := by
  let σ₀ : K →+* PadicAlgCl p := ι.comp (algebraMap K Kb)
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) := adjoin ℚ_[p] (Set.range σ₀)
  have : FiniteDimensional ℚ_[p] L := finiteDimensional_adjoin_range K σ₀
  let _ : NormedAlgebra ℚ_[p] L :=
    { toAlgebra := inferInstance
      norm_smul_le a b := norm_smul_le a (b : PadicAlgCl p) }
  have : IsUltrametricDist L := ⟨fun x y z ↦ dist_triangle_max (x : PadicAlgCl p) y z⟩
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  let σ : K →+* L := σ₀.codRestrict L fun x ↦ subset_adjoin _ _ ⟨x, rfl⟩
  have hσ : adjoin ℚ_[p] (Set.range σ) = ⊤ := by
    apply lift_injective L
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  obtain ⟨e, he⟩ := exists_ringEquiv_adicCompletion (p := p) σ hσ
  let v := embeddingPlace p σ
  have hv : v ∈ placesAboveS K S := by
    change (∏ q ∈ S.filter Nat.Prime, (q : 𝓞 K)) ∈ v.asIdeal
    exact v.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem (fun q : ℕ ↦ (q : 𝓞 K))
      (Finset.mem_filter.2 ⟨hpS, hp.out⟩)) (natCast_mem_embeddingPlace σ)
  refine ⟨v, hv, fun a ↦ Iff.rfl, ?_⟩
  -- `ℚ̄_p` as an algebraic extension of the completion
  let j : v.adicCompletion K →+* PadicAlgCl p := L.val.toRingHom.comp e.toRingHom
  let _ : Algebra (v.adicCompletion K) (PadicAlgCl p) := j.toAlgebra
  have halg : Algebra.IsAlgebraic (v.adicCompletion K) (PadicAlgCl p) := by
    refine ⟨fun x ↦ ?_⟩
    have h1 : IsAlgebraic L x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).tower_top L
    obtain ⟨f, hf, hfx⟩ := h1
    refine ⟨f.map e.symm.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 hf, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h2 : (algebraMap (v.adicCompletion K) (PadicAlgCl p)).comp e.symm.toRingHom =
        algebraMap L (PadicAlgCl p) := RingHom.ext fun y ↦
      congrArg (Subtype.val : L → PadicAlgCl p) (e.apply_symm_apply y)
    rw [h2]
    exact hfx
  let ψ : PadicAlgCl p →ₐ[v.adicCompletion K] SeparableClosure (v.adicCompletion K) :=
    IsSepClosed.lift
  have : IsAlgClosure K (SeparableClosure K) := by infer_instance
  let e₀ : SeparableClosure K ≃ₐ[K] Kb := IsAlgClosure.equiv K _ _
  have hψ (a : K) : ψ (ι (algebraMap K Kb a)) =
      algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K))
        (algebraMap K (v.adicCompletion K) a) := by
    rw [← ψ.commutes]
    exact congrArg ψ (congrArg (Subtype.val : L → PadicAlgCl p) (he a)).symm
  let τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K) :=
    { toRingHom := ψ.toRingHom.comp (ι.comp e₀.toRingEquiv.toRingHom)
      commutes' a := by
        change ψ (ι (e₀ (algebraMap K _ a))) = _
        rw [e₀.commutes, hψ]
        exact (IsScalarTower.algebraMap_apply K (v.adicCompletion K) _ a).symm }
  refine ⟨τ, fun htop x hx hx0 ↦ ?_⟩
  let b₀ : v.adicCompletion K := e.symm ⟨x, hx⟩
  have hb₀ : algebraMap (v.adicCompletion K) (PadicAlgCl p) b₀ = x :=
    congrArg (Subtype.val : L → PadicAlgCl p) (e.apply_symm_apply ⟨x, hx⟩)
  have hb0 : b₀ ≠ 0 := by
    intro h
    rw [h, map_zero] at hb₀
    exact hx0 hb₀.symm
  obtain ⟨β, hβ, z, hz⟩ := (mem_localPowers_iff τ (Units.mk0 b₀ hb0)).1
    (htop ▸ Subgroup.mem_top (Units.mk0 b₀ hb0))
  refine ⟨e₀ β, fun g hg ↦ ?_, (e z : L), (e z).2, ψ.injective ?_⟩
  · rw [← map_ramKernel_autCongr e₀ S] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    change e₀ (g' (e₀.symm (e₀ β))) = e₀ β
    rw [AlgEquiv.symm_apply_apply, hβ g' hg']
  · have h1 : ψ x = algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) b₀ := by
      rw [← hb₀, ψ.commutes]
    have h2 : ψ ((e z : L) : PadicAlgCl p) =
        algebraMap (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) z :=
      ψ.commutes _
    change ψ ((ι (e₀ β) * ((e z : L) : PadicAlgCl p)) ^ p) = ψ x
    rw [h1, map_pow, map_mul, h2, mul_pow]
    exact hz.symm

variable {K S} in
/-- **Local `p`-th roots at one of two embeddings.** Let `K` contain the `p`-th roots of unity,
`p ∈ S`, and let `ι₁, ι₂ : K̄ → ℚ̄_p` define different places of `K`. Then one of them satisfies
`LocalRoots`. -/
theorem localRoots_or (hpS : p ∈ S) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (ι₁ ι₂ : Kb →+* AlgebraicClosure ℚ_[p]) {a : 𝓞 K}
    (h₁ : ‖(ι₁ (algebraMap K Kb a) : PadicAlgCl p)‖ < 1)
    (h₂ : ¬ ‖(ι₂ (algebraMap K Kb a) : PadicAlgCl p)‖ < 1) :
    LocalRoots K Kb S p ι₁ ∨ LocalRoots K Kb S p ι₂ := by
  obtain ⟨v₁, hv₁, h₁v, τ₁, hτ₁⟩ := exists_place_localRoots K S hpS ι₁
  obtain ⟨v₂, hv₂, h₂v, τ₂, hτ₂⟩ := exists_place_localRoots K S hpS ι₂
  have hne : v₁ ≠ v₂ := by
    rintro rfl
    exact h₂ ((h₂v a).1 ((h₁v a).2 h₁))
  exact (localPowers_eq_top_or hζ hpS hne hv₁ hv₂ τ₁ τ₂).imp hτ₁ hτ₂

end SectionConjecture.Standard
