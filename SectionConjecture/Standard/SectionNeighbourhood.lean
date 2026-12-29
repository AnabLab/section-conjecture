import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.PartI.PointedRestriction

/-!
# Neighbourhoods of a section

Let `s` be a section of `π₁(X) → G_k` and `H` an open subgroup of `π₁(X)` that contains `s(G_k)`.
The fixed field `E` of the preimage of `H` in `Gal(Ω/F)` is the function field of a finite étale
cover `X'` of `X`, geometrically connected over `k`, and `s` lifts to a section for `X'`: a
*neighbourhood of `s`* (J. Stix, arXiv:0802.4125, §5.3; F. Pop and J. Stix, arXiv:1111.1354v1,
§4.4.1). The algebraic closures `Ω F` and `Ω E` are different types; they are identified over `E`.
-/

namespace SectionConjecture.Standard

open IntermediateField

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- An open subgroup that contains the image of a section surjects onto `G_k`. -/
theorem map_pi1Res_eq_top_of_section (s : GaloisSection k F) (H : Subgroup (Pi1 k F))
    (hs : ∀ g, s.toHom g ∈ H) : H.map (pi1Res k F) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ⟨s.toHom g, hs g, ?_⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  rw [← hσ]
  exact s.isSection g σ hσ

/-- **A section lifts to its neighbourhoods.** Let `H` be an open subgroup of `π₁(X)` that
contains the image of the section `s`. Its fixed field `E` is the function field of a curve over
`k`, and the fundamental group of that curve has a section. -/
theorem exists_section_of_openSubgroup [CharZero k] (hF : IsCurveFunctionField k F)
    (s : GaloisSection k F) (H : OpenSubgroup (Pi1 k F)) (hs : ∀ g, s.toHom g ∈ H) :
    let E := fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel k F)))
    IsCurveFunctionField k E ∧ Nonempty (GaloisSection k E) := by
  intro E
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hH := map_pi1Res_eq_top_of_section s H.toSubgroup hs
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  refine ⟨hE, ?_⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : IsScalarTower k E (Ω F) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k F (Ω F), IsScalarTower.algebraMap_apply k F E]
    rfl
  -- identify the two algebraic closures over `E`
  have : Algebra.IsAlgebraic E (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) E
  have : IsAlgClosure E (Ω F) := ⟨inferInstance, inferInstance⟩
  let e₀ : Ω F ≃ₐ[E] Ω E := IsAlgClosure.equiv E (Ω F) (Ω E)
  let e : Ω F →+* Ω E := e₀.toRingEquiv.toRingHom
  have heE (x : E) : e (x : Ω F) = algebraMap E (Ω E) x := e₀.commutes x
  let w : Kbar k F ≃ₐ[k] Kbar k E := algebraicClosure.algEquivOfAlgEquiv (e₀.restrictScalars k)
  have hw (x : Kbar k F) : e x = (w x : Ω E) := rfl
  have hi : (algebraMap k (Ω E)).comp (RingHom.id k) = e.comp (algebraMap k (Ω F)) :=
    RingHom.ext fun a => ((e₀.restrictScalars k).commutes a).symm
  have hrange : (algebraMap E (Ω E)).fieldRange = E.toSubfield.map e := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, heE x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, (heE ⟨x, hx⟩).symm⟩
  have hbase : (algebraMap E (Ω E)).fieldRange =
      (algebraMap k (Ω E)).fieldRange ⊔ E.toSubfield.map e := by
    refine le_antisymm (hrange.le.trans le_sup_right) (sup_le ?_ hrange.ge)
    rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap k E a, (IsScalarTower.algebraMap_apply k E (Ω E) a).symm⟩
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ (algebraMap E (Ω E)).fieldRange := by
    rw [hrange]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, E.algebraMap_mem a, rfl⟩
  -- restriction `Gal(Ω E / E) → Gal(Ω F / F)` and the induced map on fundamental groups
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e he
  obtain ⟨δ, hδi, hδc, hδr, hδ⟩ := transfer_constants hE ⊤ (RingHom.id (Kbar k F))
    (MonoidHom.id (GK k F)) Function.injective_id
    (MonoidHom.range_eq_top.mpr Function.surjective_id) (fun _ _ => rfl) e w hw j hc hj
  have hker : (inertiaKernel k F).comap j = inertiaKernel k E := by
    refine le_antisymm (fun σ hσ => ?_)
      (inertiaKernel_le_comap_restriction hF (RingHom.id k) e hi j hc hj)
    have hres : res k E σ = 1 := hδi (by
      rw [← hδ, map_one]
      exact inertiaKernel_le_ker_res hσ)
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hE (RingHom.id k) e hi hbase
      σ hres (j σ) hσ (hj σ)
  have hconst (x : Kbar k F) : e x ∈ Kbar k E := (w x).property
  obtain ⟨htr, hz⟩ := PartI.trdeg_one_of_pointed_baseChange hF hE E e hbase
  obtain ⟨ι, hι, -, hιres, hιr, -⟩ := exists_pi1_restriction H δ j hc hδ
    (surjective_res_of_curve hE) (image_geometric_restriction H e j hj hrange.ge) hker
    (geometric_restriction_surjective H e j hj hbase hconst htr hz)
  have hmem (g : GK k E) : s.toHom (δ g) ∈ ι.toMonoidHom.range := by
    rw [hιr, hδr]
    exact ⟨hs _, Subgroup.mem_top _⟩
  -- `ι` is a homeomorphism onto its image, so `s ∘ δ` lifts continuously
  have := compactSpace_pi1 k E
  have := t2Space_pi1 k F
  have hemb : Topology.IsEmbedding ι := (ι.continuous_toFun.isClosedEmbedding hι).isEmbedding
  choose f hf using hmem
  have hf' (g : GK k E) : ι (f g) = s.toHom (δ g) := hf g
  let t : GK k E →ₜ* Pi1 k E :=
    { toFun := f
      map_one' := hι (by rw [hf', map_one, map_one, map_one])
      map_mul' := fun a b => hι (by rw [hf', map_mul, map_mul, map_mul, hf', hf'])
      continuous_toFun := hemb.continuous_iff.mpr
        ((s.toHom.continuous_toFun.comp hδc).congr fun g => (hf' g).symm) }
  refine ⟨⟨t, fun g σ hσ => hδi ?_⟩⟩
  have h1 : pi1Res k F (ι (σ : Pi1 k E)) = δ (res k E σ) := hιres _
  rw [← h1, hσ]
  change pi1Res k F (ι (f g)) = δ g
  rw [hf']
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (s.toHom (δ g))
  rw [← hτ]
  exact s.isSection _ τ hτ

end SectionConjecture.Standard
