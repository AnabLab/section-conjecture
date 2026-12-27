import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.Foundations.ValuativeLift

/-!
# Stalks of an unramified morphism of curves and ramification indices

Glue for `Standard.ramIndex_eq_one_of_etale` (`Standard/EtaleUnramified.lean`). Let
`g : Y → Y'` be a formally unramified morphism, locally of finite type (for example étale), of
smooth projective curves over a perfect field `L`, with function fields `N ⊇ N'`, and let `Q` be
a place of `N/L` with restriction `P = Q ∩ N'`.

* `map_maximalIdeal_of_comp_eq`: a local homomorphism `A' → A` of local rings which is the stalk
  map of a formally unramified morphism locally of finite type, up to isomorphisms of the stalks
  with `A'` and `A`, has `𝔪_{A'} A = 𝔪_A`. This is Mathlib's
  `Algebra.FormallyUnramified.map_maximalIdeal` (Stacks 00UW) for the stalk map.
* `map_maximalIdeal_restrict_of_formallyUnramified`: the valuation rings `O_Q` and `O_P` are the
  stalks of `Y` at the centre `y` of `Q` and of `Y'` at the centre of `P`
  (`SmoothProjCurve.exists_model_stalks`, applied to the extensions over `O_Q` and `O_P` of the
  generic points given by `exists_valuativeLift`). By `valuativeLift_unique`, the centre of `P` is
  `g(y)` and `O_P → O_Q` is the stalk map of `g` at `y`. So `𝔪_P O_Q = 𝔪_Q`.
* `ramIndex_eq_one_of_map_maximalIdeal`: then a uniformiser at `P` is one at `Q`, that is,
  `e(Q|P) = 1`.
-/

namespace SectionConjecture.EtaleUnramified

open AlgebraicGeometry CategoryTheory IsLocalRing

section Algebra

/-- The condition `𝔪_A B = 𝔪_B` on a map `A → B` of local rings is invariant under
isomorphisms of `A` and `B`. -/
theorem map_maximalIdeal_of_ringEquiv {A B A' B' : Type*} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [IsLocalRing A] [IsLocalRing B] [IsLocalRing A']
    [IsLocalRing B'] (f : A →+* B) (f' : A' →+* B') (eA : A ≃+* A') (eB : B ≃+* B')
    (h : ∀ a, eB (f a) = f' (eA a)) (hf : (maximalIdeal A).map f = maximalIdeal B) :
    (maximalIdeal A').map f' = maximalIdeal B' := by
  rw [← map_ringEquiv_maximalIdeal eA, ← map_ringEquiv_maximalIdeal eB, ← hf]
  change Ideal.map f' (Ideal.map (eA : A →+* A') _) = Ideal.map (eB : B →+* B') (Ideal.map f _)
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  ext a
  exact (h a).symm

end Algebra

section Places

open WeilCurves.FunctionField

variable {k K L : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]

/-- A generator of the maximal ideal of the valuation ring of a place has order `1`. -/
theorem ord_eq_one_of_maximalIdeal_eq_span [IsFunctionField k K]
    (P : WeilCurves.FunctionField.Place k K) {v : P.1}
    (hv : maximalIdeal P.1 = Ideal.span {v}) : P.ord (v : K) = 1 := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hv
    exact (IsDiscreteValuationRing.maximalIdeal P.1).ne_bot hv
  have hval : P.valuation (v : K) = WithZero.exp (-1) := by
    change (IsDiscreteValuationRing.maximalIdeal P.1).valuation K (algebraMap P.1 K v) = _
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_singleton _ hv0 hv]
  rw [WeilCurves.FunctionField.Place.ord, hval, WithZero.log_exp, neg_neg]

variable [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [IsFunctionField k K]
  [IsFunctionField k L] [FiniteDimensional K L]

/-- If `𝔪_P O_Q = 𝔪_Q` for the place `P = Q ∩ K` below `Q`, then `e(Q|P) = 1`. -/
theorem ramIndex_eq_one_of_map_maximalIdeal (Q : WeilCurves.FunctionField.Place k L)
    (h : (maximalIdeal (Q.restrict (K := K)).1).map
      (WeilCurves.FunctionField.Place.incl (K := K) Q) =
      maximalIdeal Q.1) : ramIndex K Q = 1 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Q.restrict (K := K)).1
  have h₁ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h₂ : maximalIdeal Q.1 = Ideal.span {WeilCurves.FunctionField.Place.incl (K := K) Q ϖ} := by
    rw [← h, h₁, Ideal.map_span, Set.image_singleton]
  have hP := ord_eq_one_of_maximalIdeal_eq_span _ h₁
  have hQ : Q.ord (algebraMap K L ϖ) = 1 := ord_eq_one_of_maximalIdeal_eq_span _ h₂
  have := ord_algebraMap_eq_ramIndex_mul Q (ϖ : K)
  rw [hQ, hP, mul_one] at this
  exact this.symm

end Places

section Stalks

universe u

/-- Let `g : X → X'` be a formally unramified morphism locally of finite type, and let
`i : A' → A` be a local homomorphism of local rings which is the stalk map of `g` at a point
`y` of `X`, up to isomorphisms `𝒪_{X,y} ≅ A` and `𝒪_{X',y'} ≅ A'`, in the sense that the two
morphisms `Spec A → X'` agree. Then `𝔪_{A'} A = 𝔪_A`. -/
theorem map_maximalIdeal_of_comp_eq {X X' : Scheme.{u}} (g : X ⟶ X') [FormallyUnramified g]
    [LocallyOfFiniteType g] {A A' : Type u} [CommRing A] [CommRing A'] [IsLocalRing A]
    [IsLocalRing A'] (i : A' →+* A) [IsLocalHom i] {y : X} {y' : X'}
    (φ : X.presheaf.stalk y ≃+* A) (φ' : X'.presheaf.stalk y' ≃+* A')
    (h : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk y ≫ g =
      Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom φ'.toRingHom) ≫
        X'.fromSpecStalk y') :
    (maximalIdeal A').map i = maximalIdeal A := by
  have : IsLocalHom φ.toRingHom := isLocalHom_of_leftInverse φ.symm.toRingHom φ.left_inv
  have : IsLocalHom φ'.toRingHom := isLocalHom_of_leftInverse φ'.symm.toRingHom φ'.left_inv
  let f₁ : X'.presheaf.stalk (g y) ⟶ CommRingCat.of A :=
    g.stalkMap y ≫ CommRingCat.ofHom φ.toRingHom
  let f₂ : X'.presheaf.stalk y' ⟶ CommRingCat.of A :=
    CommRingCat.ofHom φ'.toRingHom ≫ CommRingCat.ofHom i
  have hf₁ : IsLocalHom f₁.hom := RingHom.isLocalHom_comp φ.toRingHom (g.stalkMap y).hom
  have hf₂ : IsLocalHom f₂.hom := RingHom.isLocalHom_comp i φ'.toRingHom
  have key : (SpecToEquivOfLocalRing X' (.of A)).symm ⟨g y, f₁, hf₁⟩ =
      (SpecToEquivOfLocalRing X' (.of A)).symm ⟨y', f₂, hf₂⟩ := by
    have e₁ : Spec.map f₁ =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (g.stalkMap y) :=
      Spec.map_comp _ _
    have e₂ : Spec.map f₂ =
        Spec.map (CommRingCat.ofHom i) ≫ Spec.map (CommRingCat.ofHom φ'.toRingHom) :=
      Spec.map_comp _ _
    simp only [SpecToEquivOfLocalRing_symm_apply]
    rw [e₁, e₂, Category.assoc, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact h
  obtain ⟨hy, hf⟩ := SpecToEquivOfLocalRing_eq_iff.mp ((Equiv.injective _) key)
  dsimp only at hy hf
  subst hy
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp] at hf
  have hfa (a : X'.presheaf.stalk (g y)) : φ ((g.stalkMap y).hom a) = i (φ' a) :=
    congrArg (fun ψ : X'.presheaf.stalk (g y) ⟶ CommRingCat.of A ↦ ψ.hom a) hf
  refine map_maximalIdeal_of_ringEquiv (g.stalkMap y).hom i φ' φ hfa ?_
  algebraize [(g.stalkMap y).hom]
  have : IsLocalHom (algebraMap (X'.presheaf.stalk (g y)) (X.presheaf.stalk y)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap y).hom
  have : Algebra.EssFiniteType (X'.presheaf.stalk (g y)) (X.presheaf.stalk y) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap g y
  have : Algebra.FormallyUnramified (X'.presheaf.stalk (g y)) (X.presheaf.stalk y) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap g y
  exact Algebra.FormallyUnramified.map_maximalIdeal

end Stalks

section Curves

/-- Let `g : Y → Y'` be a morphism of smooth projective curves over a perfect field `L` which is
formally unramified and locally of finite type (for example étale), and let `N ⊇ N'` be their
function fields (through the flat monomorphisms `η` and `η'`, compatibly with `g`). Then every
place `Q` of `N/L` with restriction `P = Q ∩ N'` has `𝔪_P O_Q = 𝔪_Q`: the inclusion
`O_P → O_Q` is the stalk map of `g` at the centre of `Q`. -/
theorem map_maximalIdeal_restrict_of_formallyUnramified {L : Type} [Field L] [PerfectField L]
    {Y Y' : SmoothProjCurve L} (g : Y.toOver ⟶ Y'.toOver) [FormallyUnramified g.left]
    [LocallyOfFiniteType g.left]
    {N N' : Type} [Field N] [Field N'] [Algebra L N] [Algebra L N'] [Algebra N' N]
    [IsScalarTower L N' N] [FiniteDimensional N' N] (hN : IsCurveFunctionField L N)
    (hN' : IsCurveFunctionField L N') (η : SAV.spec L N ⟶ Y.toOver)
    (hη : Flat η.left ∧ Mono η.left) (η' : SAV.spec L N' ⟶ Y'.toOver)
    (hη' : Flat η'.left ∧ Mono η'.left)
    (hg : η ≫ g = SAV.specMap (IsScalarTower.toAlgHom L N' N) ≫ η') :
    haveI := hN.isFunctionField
    haveI := hN'.isFunctionField
    ∀ Q : WeilCurves.FunctionField.Place L N,
      (maximalIdeal (Q.restrict (K := N')).1).map
        (WeilCurves.FunctionField.Place.incl (K := N') Q) = maximalIdeal Q.1 := by
  have := hN.isFunctionField
  have := hN'.isFunctionField
  intro Q
  set P := Q.restrict (K := N')
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : IsLocallyNoetherian Y.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y.toOver.hom
  have : IsIntegral Y'.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y'.toOver.hom
  have : IsLocallyNoetherian Y'.toOver.left :=
    LocallyOfFiniteType.isLocallyNoetherian Y'.toOver.hom
  obtain ⟨e, t, -, hst⟩ := Y.exists_model_stalks η hη.1 hη.2
  obtain ⟨e', t', -, hst'⟩ := Y'.exists_model_stalks η' hη'.1 hη'.2
  let : Algebra L Q.1 := Q.baseHom.toAlgebra
  have : IsScalarTower L Q.1 N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra L P.1 := P.baseHom.toAlgebra
  have : IsScalarTower L P.1 N' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨l, hl⟩ := exists_valuativeLift Q.1 η
  obtain ⟨l', hl'⟩ := exists_valuativeLift P.1 η'
  let i : P.1 →ₐ[L] Q.1 :=
    { WeilCurves.FunctionField.Place.incl (K := N') Q with
      commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply L N' N c).symm }
  have hi : (IsScalarTower.toAlgHom L Q.1 N).comp i =
      (IsScalarTower.toAlgHom L N' N).comp (IsScalarTower.toAlgHom L P.1 N') :=
    AlgHom.ext fun _ ↦ rfl
  have hll : l ≫ g = SAV.specMap i ≫ l' := by
    apply valuativeLift_unique Q.1
    rw [← Category.assoc, hl, hg, ← hl', ← Category.assoc, ← Category.assoc,
      ← SAV.specMap_comp, ← SAV.specMap_comp, hi]
  have hV : ∀ f : N, f ∈ Q.1 ↔ 0 ≤ (Place.ofWC Q).ord f := fun f ↦
    Q.mem_iff_ord_nonneg.trans
      ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, (Place.ofWC Q).ord_zero]) id, Or.inr⟩
  have hV' : ∀ f : N', f ∈ P.1 ↔ 0 ≤ (Place.ofWC P).ord f := fun f ↦
    P.mem_iff_ord_nonneg.trans
      ⟨fun h ↦ h.elim (fun h0 ↦ by rw [h0, (Place.ofWC P).ord_zero]) id, Or.inr⟩
  obtain ⟨φ, -, hφ⟩ := hst (Place.ofWC Q) Q.1 hV l.left (congrArg (·.left) hl)
  obtain ⟨φ', -, hφ'⟩ := hst' (Place.ofWC P) P.1 hV' l'.left (congrArg (·.left) hl')
  refine map_maximalIdeal_of_comp_eq g.left (WeilCurves.FunctionField.Place.incl (K := N') Q)
    φ φ' ?_
  rw [← Category.assoc, hφ, hφ']
  exact congrArg (·.left) hll

end Curves

end SectionConjecture.EtaleUnramified
