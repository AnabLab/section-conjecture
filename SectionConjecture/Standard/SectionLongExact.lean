import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# The long exact sequence along a sequence with a continuous section

Let `0 → X → Y → Z → 0` be a sequence of topological representations of a locally compact group
`G` over `ℤ` in which `X → Y` is an embedding, exact in the middle, and `Y → Z` has a continuous
family of sections `σ : G × Z → Y` with `k • σ(h, z) = σ(k h, k • z)`. Then the homogeneous
continuous cochains form a short exact sequence of complexes
(`shortExact_continuousCochains_of_section`, from TauCeti's `cochainsMap_id_f_exact` and
`cochainsMap_id_f_surjective_of_section`), and the snake lemma gives the long exact sequence
`Hⁿ(G, X) → Hⁿ(G, Y) → Hⁿ(G, Z) → Hⁿ⁺¹(G, X)`. This file records its exactness at `Hⁿ(G, Y)`
(`exists_coeffMap_eq_of_coeffMap_eq_zero_of_section`) and at `Hⁿ(G, Z)`
(`exists_connecting_of_section`).

TauCeti's long exact sequence (`TauCeti.ContCohomology.DiscreteShortExact.delta`) is stated for
discrete coefficients; `Standard/SectionCokernel.lean` uses the same argument for the cokernel of
`Hⁿ(G, Y) → Hⁿ(G, Z)`.
-/

open CategoryTheory Topology

namespace SectionConjecture.Standard

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- If `0 → X → Y → Z → 0` is exact, with `X → Y` an embedding and `Y → Z` admitting an
equivariant continuous family of sections, then the homogeneous continuous cochains, with their
topologies forgotten, form a short exact sequence of complexes. -/
theorem shortExact_continuousCochains_of_section (S : ShortComplex (TopRep.{u} ℤ G))
    (hf : IsEmbedding S.f.hom) (hfg : Function.Exact S.f.hom S.g.hom)
    (σ : C(G × S.X₃.V, S.X₂.V)) (hσ : ∀ h z, S.g.hom (σ (h, z)) = z)
    (hσ' : ∀ k h z, S.X₂.ρ k (σ (h, z)) = σ (k * h, S.X₃.ρ k z)) :
    ((S.map (continuousCochainsFunctor ℤ G)).map
      ((forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)).mapHomologicalComplex _)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
    ModuleCat.shortComplex_shortExact _ (cochainsMap_id_f_exact hf hfg i)
      (fun _ _ h ↦ Subtype.ext (resolutionMap_injective (ContinuousMonoidHom.id G) S.f
        Function.surjective_id hf.injective (i + 1) (congrArg Subtype.val h)))
      (cochainsMap_id_f_surjective_of_section S.g σ hσ hσ' i)

/-- **Exactness at `Hⁿ(G, Y)`.** If `0 → X → Y → Z → 0` is exact, with `X → Y` an embedding and
`Y → Z` admitting an equivariant continuous family of sections, then a class of `Hⁿ(G, Y)` that
vanishes in `Hⁿ(G, Z)` comes from `Hⁿ(G, X)`. -/
theorem exists_coeffMap_eq_of_coeffMap_eq_zero_of_section (S : ShortComplex (TopRep.{u} ℤ G))
    (hf : IsEmbedding S.f.hom) (hfg : Function.Exact S.f.hom S.g.hom)
    (σ : C(G × S.X₃.V, S.X₂.V)) (hσ : ∀ h z, S.g.hom (σ (h, z)) = z)
    (hσ' : ∀ k h z, S.X₂.ρ k (σ (h, z)) = σ (k * h, S.X₃.ρ k z)) {n : ℕ}
    (y : continuousCohomology n S.X₂) (hy : coeffMap S.g n y = 0) :
    ∃ x, coeffMap S.f n x = y := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let K := (S.map (continuousCochainsFunctor ℤ G)).map (F.mapHomologicalComplex _)
  have hK : K.ShortExact := shortExact_continuousCochains_of_section S hf hfg σ hσ hσ'
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hK.homology_exact₂ n)
  let e₁ := (S.X₁.homogeneousCochains.sc n).mapHomologyIso F
  let e₂ := (S.X₂.homogeneousCochains.sc n).mapHomologyIso F
  let e₃ := (S.X₃.homogeneousCochains.sc n).mapHomologyIso F
  have hg : e₃.hom.hom ((HomologicalComplex.homologyMap K.g n).hom (e₂.inv.hom y)) = 0 := by
    have h := congr($(forget₂_map_coeffMap S.g n).hom y)
    exact h.symm.trans hy
  have hg' : (HomologicalComplex.homologyMap K.g n).hom (e₂.inv.hom y) = 0 :=
    e₃.toLinearEquiv.injective (hg.trans (map_zero e₃.toLinearEquiv).symm)
  obtain ⟨a, ha⟩ := (hex _).1 hg'
  refine ⟨e₁.hom.hom a, ?_⟩
  have h := congr($(forget₂_map_coeffMap S.f n).hom (e₁.hom.hom a))
  refine h.trans ?_
  change e₂.hom.hom ((HomologicalComplex.homologyMap K.f n).hom ((e₁.hom ≫ e₁.inv).hom a)) = y
  rw [Iso.hom_inv_id]
  change e₂.hom.hom ((HomologicalComplex.homologyMap K.f n).hom a) = y
  rw [ha]
  change (e₂.inv ≫ e₂.hom).hom y = y
  rw [Iso.inv_hom_id]
  rfl

/-- **Exactness at `Hⁿ(G, Z)`.** If `0 → X → Y → Z → 0` is exact, with `X → Y` an embedding and
`Y → Z` admitting an equivariant continuous family of sections, then there is a connecting map
`Hⁿ(G, Z) → Hⁿ⁺¹(G, X)` whose kernel consists of classes coming from `Hⁿ(G, Y)`. -/
theorem exists_connecting_of_section (S : ShortComplex (TopRep.{u} ℤ G))
    (hf : IsEmbedding S.f.hom) (hfg : Function.Exact S.f.hom S.g.hom)
    (σ : C(G × S.X₃.V, S.X₂.V)) (hσ : ∀ h z, S.g.hom (σ (h, z)) = z)
    (hσ' : ∀ k h z, S.X₂.ρ k (σ (h, z)) = σ (k * h, S.X₃.ρ k z)) (n : ℕ) :
    ∃ δ : continuousCohomology n S.X₃ →+ continuousCohomology (n + 1) S.X₁,
      ∀ w, δ w = 0 → ∃ y, coeffMap S.g n y = w := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let K := (S.map (continuousCochainsFunctor ℤ G)).map (F.mapHomologicalComplex _)
  have hK : K.ShortExact := shortExact_continuousCochains_of_section S hf hfg σ hσ hσ'
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hK.homology_exact₃ n (n + 1) rfl)
  let e₁ := (S.X₁.homogeneousCochains.sc (n + 1)).mapHomologyIso F
  let e₂ := (S.X₂.homogeneousCochains.sc n).mapHomologyIso F
  let e₃ := (S.X₃.homogeneousCochains.sc n).mapHomologyIso F
  refine ⟨e₁.hom.hom.toAddMonoidHom.comp ((hK.δ n (n + 1) rfl).hom.toAddMonoidHom.comp
    e₃.inv.hom.toAddMonoidHom), fun w hw ↦ ?_⟩
  have hw' : (hK.δ n (n + 1) rfl).hom (e₃.inv.hom w) = 0 :=
    e₁.toLinearEquiv.injective (hw.trans (map_zero e₁.toLinearEquiv).symm)
  obtain ⟨c, hc⟩ := (hex _).1 hw'
  refine ⟨e₂.hom.hom c, ?_⟩
  have h := congr($(forget₂_map_coeffMap S.g n).hom (e₂.hom.hom c))
  refine h.trans ?_
  change e₃.hom.hom ((HomologicalComplex.homologyMap K.g n).hom ((e₂.hom ≫ e₂.inv).hom c)) = w
  rw [Iso.hom_inv_id]
  change e₃.hom.hom ((HomologicalComplex.homologyMap K.g n).hom c) = w
  rw [hc]
  change (e₃.inv ≫ e₃.hom).hom w = w
  rw [Iso.inv_hom_id]
  rfl

end SectionConjecture.Standard
