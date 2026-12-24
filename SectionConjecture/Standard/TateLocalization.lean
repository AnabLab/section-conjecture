import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.CocycleRepresentatives
import SectionConjecture.Standard.TateTransport

/-!
# Transport of Tate localization over one place

For the localization step in Lemma 5.3 of the draft, a change of embedding conjugates the
decomposition map. On continuous one-cocycles the resulting difference is a coboundary.
-/

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard

noncomputable section

variable {K Kb L : Type} [Field K] [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [Field L] [Algebra K L] (A : AbVar K) (p : ℕ) [Fact p.Prime]

private theorem exists_precomp (i j : Kb →ₐ[K] AlgebraicClosure L) :
    ∃ g : Gal(Kb/K), ∀ x, i (g x) = j x := by
  let : Normal K Kb := IsAlgClosure.normal K Kb
  let : Normal K i.fieldRange := i.equivFieldRange.transfer_normal.mp inferInstance
  let f := j.comp i.equivFieldRange.symm.toAlgHom
  have hj (x : Kb) : j x ∈ i.fieldRange := by
    rw [← AlgHom.fieldRange_of_normal f]
    exact ⟨i.equivFieldRange x, congrArg j (i.equivFieldRange.symm_apply_apply x)⟩
  let u := j.codRestrict i.fieldRange.toSubalgebra hj
  let g := i.equivFieldRange.symm.toAlgHom.comp u
  refine ⟨AlgEquiv.ofBijective g (AlgHom.normal_bijective K Kb Kb g), fun x ↦ ?_⟩
  exact congrArg Subtype.val (i.equivFieldRange.apply_symm_apply (u x))

/-- The two decomposition maps and coefficient maps associated to different embeddings
give the same localization in degree one. -/
theorem locTate_eq_of_embeddings (i j : Kb →ₐ[K] AlgebraicClosure L)
    (z : continuousCohomology 1 (globalTateRep A Kb p)) :
    locTate i 1 z = locTate j 1 z := by
  obtain ⟨g, hg⟩ := exists_precomp i j
  have hconj (σ : Field.absoluteGaloisGroup L) :
      g * decompHom j σ = decompHom i σ * g := by
    apply AlgEquiv.ext
    intro x
    apply i.injective
    change i (g (decompHom j σ x)) = i (decompHom i σ (g x))
    rw [hg, decompHom_spec, decompHom_spec, hg]
  let f := tateComparison (A := A) (p := p) i
  let f' := tateComparison (A := A) (p := p) j
  have hcoef (t : globalTateRep A Kb p) :
      f.hom ((globalTateRep A Kb p).ρ g t) = f'.hom t := by
    refine TateModule.ext fun n ↦ Subtype.ext ?_
    change A.map i (A.map g.toAlgHom _) = A.map j _
    rw [← A.map_comp, show i.comp g.toAlgHom = j from AlgHom.ext hg]
  obtain ⟨c, rfl⟩ := cocycleClass_surjective (continuous_globalTateRep A Kb p) z
  let t := f.hom (c.val g)
  have hc : (⟨_, comp_mem_contZ1 (decompHom j) f' c⟩ : contZ1 (tateRep A L p)) -
      ⟨_, comp_mem_contZ1 (decompHom i) f c⟩ =
      ⟨_, coboundary_mem_contZ1 (continuous_tateRep A L p) t⟩ := by
    refine Subtype.ext (funext fun σ ↦ ?_)
    change f'.hom (c.val (decompHom j σ)) - f.hom (c.val (decompHom i σ)) =
      (tateRep A L p).ρ σ t - t
    have h := congrArg (fun x ↦ f.hom (c.val x)) (hconj σ)
    have hact : f.hom ((globalTateRep A Kb p).ρ (decompHom i σ) (c.val g)) =
        (tateRep A L p).ρ σ t := congr($(f.hom.isIntertwining' σ) (c.val g))
    simp only [(mem_contZ1_iff.mp c.2).2, map_add, hcoef, hact] at h
    change t + _ = _ at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, h, add_comm])
  unfold locTate
  rw [map_cocycleClass _ _ _ (continuous_tateRep A L p),
    map_cocycleClass _ _ _ (continuous_tateRep A L p)]
  symm
  rw [← sub_eq_zero, ← map_sub, hc, cocycleClass_coboundary]

end

end SectionConjecture.Standard

namespace SectionConjecture.Standard.TateTransport

noncomputable section

section

variable {R : Type} [Ring R] [TopologicalSpace R]
  {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep R G} {Y : TopRep R H}

private theorem map_leftInverse
    (φ : H →ₜ* G) (ψ : G →ₜ* H)
    (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (g : TopRep.res (ψ : G →* H) Y ⟶ X)
    (hX : Continuous fun p : G × X ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y ↦ Y.ρ p.1 p.2)
    (hφ : ∀ a, φ (ψ a) = a) (hf : ∀ x : X, g.hom (f.hom x) = x)
    (z : continuousCohomology 1 X) :
    ContinuousCohomology.map ψ g 1 (ContinuousCohomology.map φ f 1 z) = z := by
  obtain ⟨c, rfl⟩ := cocycleClass_surjective hX z
  rw [map_cocycleClass φ f hX hY, map_cocycleClass ψ g hY hX]
  congr 1
  refine Subtype.ext (funext fun a ↦ ?_)
  change g.hom (f.hom (c.val (φ (ψ a)))) = c.val a
  rw [hφ, hf]

end

variable {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
  (A : AbVar K) (p : ℕ) [Fact p.Prime] (e : L ≃ₐ[K] L')
  (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
  (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
    algebraMap L' (AlgebraicClosure L') (e x))

/-- The linear equivalence on local Tate cohomology induced by an isomorphism of fields. -/
def equiv : continuousCohomology 1 (tateRep A L p) ≃ₗ[ℤ_[p]]
    continuousCohomology 1 (tateRep A L' p) :=
  let φ := galMap e E he
  let ψ := galMap e.symm E.symm (extends_symm e E he)
  let f := tateMap A p e E he
  let g := tateMap A p e.symm E.symm (extends_symm e E he)
  { (ContinuousCohomology.map φ f 1).hom.toLinearMap with
    invFun := ContinuousCohomology.map ψ g 1
    left_inv := map_leftInverse φ ψ f g (continuous_tateRep A L p) (continuous_tateRep A L' p)
      (galMap_apply_symm_apply e E he) (tateMap_symm_apply_apply A p e E he)
    right_inv := map_leftInverse ψ φ g f (continuous_tateRep A L' p) (continuous_tateRep A L p)
      (galMap_symm_apply_apply e E he) (tateMap_apply_symm_apply A p e E he) }

/-- The isomorphism identifies the integral Kummer images. -/
theorem map_kummerImage [CharZero K] :
    (kummerImage A L p).map (equiv A p e E he).toLinearMap = kummerImage A L' p := by
  rw [kummerImage, Submodule.map_span, kummerImage, ← Set.range_comp]
  congr 1
  have h : (equiv A p e E he).toLinearMap ∘ kummer A L p =
      kummer A L' p ∘ A.map e.toAlgHom :=
    funext (map_kummer A p e E he)
  rw [h, Set.range_comp]
  have hs : Function.Surjective (A.map e.toAlgHom) := by
    intro P
    refine ⟨A.map e.symm.toAlgHom P, ?_⟩
    rw [← A.map_comp, show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K _ from
      AlgHom.ext e.apply_symm_apply, A.map_id]
  rw [Set.range_eq_univ.mpr hs, Set.image_univ]

/-- Compatibility with the localization of an arbitrary global cohomology class. -/
theorem equiv_locTate {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
    (i : Kb →ₐ[K] AlgebraicClosure L) (j : Kb →ₐ[K] AlgebraicClosure L')
    (z : continuousCohomology 1 (globalTateRep A Kb p)) :
    equiv A p e E he (locTate i 1 z) = locTate j 1 z := by
  let i' := E.toAlgHom.comp i
  have hd (σ : Field.absoluteGaloisGroup L') :
      decompHom i (galMap e E he σ) = decompHom i' σ := by
    symm
    rw [decompHom_eq_iff]
    intro x
    change E (i (decompHom i (galMap e E he σ) x)) = AlgEquiv.toAlgHom σ (E (i x))
    rw [decompHom_spec]
    change E (AlgEquiv.toAlgHom (galMap e E he σ) (i x)) = _
    rw [galMap_apply, E.apply_symm_apply]
  refine Eq.trans ?_ (locTate_eq_of_embeddings A p i' j z)
  obtain ⟨c, rfl⟩ := cocycleClass_surjective (continuous_globalTateRep A Kb p) z
  change ContinuousCohomology.map (galMap e E he) (tateMap A p e E he) 1 _ = _
  unfold locTate
  rw [map_cocycleClass (decompHom i) _ _ (continuous_tateRep A L p),
    map_cocycleClass (galMap e E he) (tateMap A p e E he) (continuous_tateRep A L p)
      (continuous_tateRep A L' p),
    map_cocycleClass (decompHom i') (tateComparison i') (continuous_globalTateRep A Kb p)
      (continuous_tateRep A L' p)]
  congr 1
  refine Subtype.ext (funext fun σ ↦ ?_)
  change (tateMap A p e E he).hom
    ((tateComparison (A := A) (p := p) i).hom (c.val (decompHom i (galMap e E he σ)))) =
    (tateComparison (A := A) (p := p) i').hom (c.val (decompHom i' σ))
  rw [hd]
  refine TateModule.ext fun n ↦ Subtype.ext ?_
  rw [proj_tateMap, proj_tateComparison, proj_tateComparison, ← A.map_comp]

end

end SectionConjecture.Standard.TateTransport
