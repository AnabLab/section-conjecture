import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Cokernels of coefficient maps along a sequence with a continuous section

Let `0 → X → Y → Z → 0` be a sequence of topological representations of a locally compact group
`G` over `ℤ` in which `X → Y` is an embedding, exact in the middle, and `Y → Z` has a continuous
family of sections `σ : G × Z → Y` with `k • σ(h, z) = σ(k h, k • z)`. Then the homogeneous
continuous cochains form a short exact sequence of complexes (TauCeti's
`cochainsMap_id_f_exact` and `cochainsMap_id_f_surjective_of_section`), so the snake lemma
gives the exact sequence `Hⁿ(G, Y) → Hⁿ(G, Z) → Hⁿ⁺¹(G, X)`. In particular, an integer killing
`Hⁿ⁺¹(G, X)` kills the cokernel of `Hⁿ(G, Y) → Hⁿ(G, Z)` (`exists_coeffMap_eq_nsmul_of_section`).

TauCeti's long exact sequence (`TauCeti.ContCohomology.DiscreteShortExact.delta`) is stated for
discrete coefficients; this is the same argument for coefficients such as `T_pA`, with its
inverse-limit topology, where a section exists because the quotient is discrete.
-/

open CategoryTheory Topology

namespace SectionConjecture.Standard

open _root_.ContinuousCohomology TauCeti.ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- If `0 → X → Y → Z → 0` is exact, with `X → Y` an embedding and `Y → Z` admitting an
equivariant continuous family of sections, then an integer killing `Hⁿ⁺¹(G, X)` kills the
cokernel of `Hⁿ(G, Y) → Hⁿ(G, Z)`. -/
theorem exists_coeffMap_eq_nsmul_of_section (S : ShortComplex (TopRep.{u} ℤ G))
    (hf : IsEmbedding S.f.hom) (hfg : Function.Exact S.f.hom S.g.hom)
    (σ : C(G × S.X₃.V, S.X₂.V)) (hσ : ∀ h z, S.g.hom (σ (h, z)) = z)
    (hσ' : ∀ k h z, S.X₂.ρ k (σ (h, z)) = σ (k * h, S.X₃.ρ k z)) {n m : ℕ}
    (hm : ∀ x : continuousCohomology (n + 1) S.X₁, m • x = 0)
    (w : continuousCohomology n S.X₃) :
    ∃ y, coeffMap S.g n y = m • w := by
  let F := forget₂ (TopModuleCat.{u} ℤ) (ModuleCat.{u} ℤ)
  let K := (S.map (continuousCochainsFunctor ℤ G)).map (F.mapHomologicalComplex _)
  have hK : K.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦
      ModuleCat.shortComplex_shortExact _ (cochainsMap_id_f_exact hf hfg i)
        (fun a b h ↦ Subtype.ext (resolutionMap_injective (ContinuousMonoidHom.id G) S.f
          Function.surjective_id hf.injective (i + 1) (congrArg Subtype.val h)))
        (cochainsMap_id_f_surjective_of_section S.g σ hσ hσ' i)
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (hK.homology_exact₃ n (n + 1) rfl)
  let e₁ := (S.X₁.homogeneousCochains.sc (n + 1)).mapHomologyIso F
  let e₂ := (S.X₂.homogeneousCochains.sc n).mapHomologyIso F
  let e₃ := (S.X₃.homogeneousCochains.sc n).mapHomologyIso F
  let a := e₃.inv.hom w
  have h0 : (hK.δ n (n + 1) rfl).hom (m • a) = 0 := by
    apply e₁.toLinearEquiv.injective
    refine (map_nsmul (e₁.hom.hom.toAddMonoidHom.comp (hK.δ n (n + 1) rfl).hom.toAddMonoidHom)
      m a).trans ((hm _).trans (_root_.map_zero e₁.toLinearEquiv).symm)
  obtain ⟨c, hc⟩ := (hex (m • a)).1 h0
  refine ⟨e₂.hom.hom c, ?_⟩
  have h := congr($(forget₂_map_coeffMap S.g n).hom (e₂.hom.hom c))
  refine h.trans ?_
  change e₃.hom.hom ((HomologicalComplex.homologyMap K.g n).hom ((e₂.hom ≫ e₂.inv).hom c)) =
    m • w
  rw [Iso.hom_inv_id]
  change e₃.hom.hom ((HomologicalComplex.homologyMap K.g n).hom c) = m • w
  rw [hc]
  refine (map_nsmul e₃.hom.hom.toAddMonoidHom m a).trans ?_
  change m • (e₃.inv ≫ e₃.hom).hom w = m • w
  rw [Iso.inv_hom_id]
  rfl

end SectionConjecture.Standard
