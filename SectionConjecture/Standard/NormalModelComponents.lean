import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import SectionConjecture.Curves.FunctionField
import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.PartI.SpecialFibrePoints
import SectionConjecture.Standard.FunctionFieldPoint
import SectionConjecture.Standard.NormalModelRealize
import SectionConjecture.Standard.NormalModelStalk
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# The components of the special fibre of a normal model

The local algebra of normal models of curves over a discrete valuation ring `O`, for the split of S1
(#1977). The components of the special fibre of a normal model `𝒳` are given by their generic points
(`IsComponentPoint`).

* `NormalModel.exists_isComponentPoint_specializes`, `NormalModel.finite_setOf_isComponentPoint`
  (proved): the components cover the special fibre, and there are finitely many.
* N6.1 `NormalModel.exists_isComponentValuation` (proved): the local ring at the generic point of a
  component is a discrete valuation ring of `F` over `O`.
* N6.2 `NormalModel.isFunctionField_residueField` (proved): its residue field is a function field of
  one variable over the residue field of `O`.
* `NormalModel.eq_of_isComponentValuation` (proved): a valuation belongs to one component only.
* N1b.3b `NormalModel.isComponentPoint_iff_not_isClosed`: the generic points of the components are
  the points of the special fibre that are not closed.
* N1b.3c `NormalModel.isComponentValuation_of_hom`: a morphism of models preserves the valuation of
  a component that it does not contract. -/

noncomputable section

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K} {X : SmoothProjCurve K}
  {F : Type} [Field F] [Algebra K F]

section Topology

variable [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)

/-- The underlying space of a normal model is noetherian. -/
theorem NormalModel.noetherianSpace : TopologicalSpace.NoetherianSpace 𝒳.sch.left := by
  have : IsLocallyNoetherian 𝒳.sch.left := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have : CompactSpace 𝒳.sch.left := QuasiCompact.compactSpace_of_compactSpace 𝒳.sch.hom
  have : IsNoetherian 𝒳.sch.left := {}
  infer_instance

/-- There are finitely many points of the special fibre from which every point of the special fibre
specializes. -/
private theorem exists_finite_specializes : ∃ T : Set 𝒳.sch.left, T.Finite ∧
    (∀ t ∈ T, 𝒳.sch.hom.base t = closedPoint O) ∧
    ∀ x, 𝒳.sch.hom.base x = closedPoint O → ∃ t ∈ T, t ⤳ x := by
  have := 𝒳.noetherianSpace
  have hZ : IsClosed (𝒳.sch.hom.base ⁻¹' {closedPoint O}) :=
    (isClosed_singleton_closedPoint O).preimage 𝒳.sch.hom.continuous
  obtain ⟨S, hSf, hS, hSi, hSZ⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine ⟨{x | ∃ t ∈ S, IsGenericPoint x t}, ?_, ?_, ?_⟩
  · refine Set.Finite.subset (hSf.biUnion (t := fun t => {x | IsGenericPoint x t}) fun t _ =>
      Set.Subsingleton.finite fun a ha b hb => ha.eq hb) ?_
    rintro x ⟨t, ht, hx⟩
    exact Set.mem_biUnion ht hx
  · rintro x ⟨t, ht, hx⟩
    exact (hSZ ▸ Set.subset_sUnion_of_mem ht : t ⊆ _) hx.mem
  · intro x hx
    obtain ⟨t, ht, hxt⟩ : x ∈ ⋃₀ S := hSZ ▸ hx
    obtain ⟨y, hy⟩ := QuasiSober.sober (hSi t ht) (hS t ht)
    exact ⟨y, ⟨t, ht, hy⟩, hy.specializes hxt⟩

/-- The special fibre has finitely many components. -/
theorem NormalModel.finite_setOf_isComponentPoint : {ξ | 𝒳.IsComponentPoint ξ}.Finite := by
  obtain ⟨T, hT, hTc, hTx⟩ := exists_finite_specializes 𝒳
  refine hT.subset fun ξ hξ => ?_
  obtain ⟨t, ht, htξ⟩ := hTx ξ hξ.1
  exact hξ.2 t (hTc t ht) htξ ▸ ht

/-- Every point of the special fibre lies on a component. -/
theorem NormalModel.exists_isComponentPoint_specializes (x : 𝒳.sch.left)
    (hx : 𝒳.sch.hom.base x = closedPoint O) : ∃ ξ, 𝒳.IsComponentPoint ξ ∧ ξ ⤳ x := by
  obtain ⟨T, hT, hTc, hTx⟩ := exists_finite_specializes 𝒳
  let _ := specializationPreorder 𝒳.sch.left
  obtain ⟨t, ht, htx⟩ := hTx x hx
  -- a maximal element among the generizations of `x` in `T`
  obtain ⟨m, hm, hmax⟩ := (hT.inter_of_left {t | t ⤳ x}).exists_maximal ⟨t, ht, htx⟩
  refine ⟨m, ⟨hTc m hm.1, fun y hy hym => ?_⟩, hm.2⟩
  obtain ⟨u, hu, huy⟩ := hTx y hy
  have h1 : u ⤳ m := huy.trans hym
  have h2 : m ⤳ u := hmax ⟨hu, h1.trans hm.2⟩ h1
  exact (hym.antisymm (h2.trans huy)).eq

end Topology

/-- The generic point `Spec F → 𝒳` of a normal model is dominant, since it is flat. -/
theorem NormalModel.isDominant_genericPoint [IsFractionRing O K] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left) : IsDominant (𝒳.genericPoint η) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
    Flat.SpecMap_iff.mpr
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors O)))
  have : Flat (𝒳.genericPoint η) := by
    have : IsIso 𝒳.generic.inv.left := inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
    have : Flat (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :=
      inferInstance
    exact MorphismProperty.comp_mem @Flat _ _ hη
      (MorphismProperty.comp_mem @Flat _ _ (inferInstanceAs (Flat 𝒳.generic.inv.left)) this)
  have : Nonempty (Spec (.of F)) := inferInstanceAs (Nonempty (PrimeSpectrum F))
  exact Scheme.Hom.isDominant_of_flat _

/-- A morphism `Spec v → 𝒳` that extends the generic point lies over `Spec v → Spec O`. -/
theorem NormalModel.comp_hom_eq (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    {v : ValuationSubring F} (hv : v.comap (algebraMap K F) = O) {φ : Spec (.of v) ⟶ 𝒳.sch.left}
    (hφ : Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ = 𝒳.genericPoint η) :
    φ ≫ 𝒳.sch.hom = Spec.map (CommRingCat.ofHom (FundamentalInequality.toMap hv)) := by
  obtain ⟨a, ha⟩ := Spec.map_surjective (φ ≫ 𝒳.sch.hom)
  have h := 𝒳.genericPoint_comp_hom η
  rw [← hφ, Category.assoc, ← ha, ← Spec.map_comp] at h
  rw [← ha]
  congr 1
  ext x
  exact congr(($(Spec.map_injective h)).hom x)

/-- (N6.1 of the split of S1, #1977.) Let `O` be a discrete valuation ring, `X`
a smooth projective curve over its fraction field `K` with function field `F`, `𝒳` a normal model of
`X` over `O`, and `ξ` the generic point of a component of the special fibre. Then the local ring
`𝒪_{𝒳,ξ}` is a (discrete) valuation ring `v` of `F` with `v ∩ K = O`.

Proof (`NormalModelStalk.exists_valuationSubring_of_isIntegrallyClosed`).
Let `π` be a uniformizer of `O`. The prime ideal of `ξ` is minimal over `(π)`, and `π ≠ 0` in the
local rings of the integral scheme `𝒳`, which is flat over `O`. So `𝒪_{𝒳,ξ}` has dimension `1` by
Krull's principal ideal theorem (H. Matsumura, *Commutative Ring Theory*, Cambridge, 1986, Theorem
13.5). It is noetherian and normal, hence a discrete valuation ring (ibid., Theorem 11.2), with
fraction field `F`; it contains `O`, and `ξ` lies over the closed point, so `v ∩ K = O`. See Q. Liu,
*Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §8.3. -/
theorem NormalModel.exists_isComponentValuation [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) (ξ : 𝒳.sch.left)
    (hξ : 𝒳.IsComponentPoint ξ) :
    ∃ v : ValuationSubring F, v.comap (algebraMap K F) = O ∧ 𝒳.IsComponentValuation η v ξ := by
  obtain ⟨_, _⟩ := hη
  have : IsLocallyNoetherian 𝒳.sch.left := LocallyOfFiniteType.isLocallyNoetherian 𝒳.sch.hom
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap O K))) :=
    TauCeti.isOpenImmersion_Spec_map_fractionRing O K
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O K)))
  have hi : IsOpenImmersion i := inferInstance
  have he : IsIso 𝒳.generic.inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map 𝒳.generic.inv))
  have : Flat (𝒳.genericPoint η) :=
    inferInstanceAs (Flat (η.left ≫ (𝒳.generic.inv.left ≫ i :)))
  have : Mono (𝒳.genericPoint η) :=
    inferInstanceAs (Mono (η.left ≫ (𝒳.generic.inv.left ≫ i :)))
  obtain ⟨v, φ, hv, hφ, hφξ, hiso⟩ :=
    NormalModelStalk.exists_valuationSubring_of_isIntegrallyClosed O 𝒳.sch.hom ξ hξ.1 hξ.2
      (𝒳.genericPoint η) (𝒳.genericPoint_comp_hom η)
  exact ⟨v, hv, hξ, φ, hφ, hφξ, hiso⟩

/-- (N6.2 of the split of S1, #1977.) Let `O` be a discrete valuation ring, `X`
a smooth projective curve over its fraction field `K` with function field `F`, `𝒳` a normal model of
`X` over `O`, and `v` the valuation ring of a component of the special fibre. Then the residue field
`κ(v)` is a function field of one variable over the residue field `κ(O)`.

See Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.4, Proposition 4.16, and
§2.5, Proposition 5.19. The proof here is local
(`NormalModelStalk.isFunctionField_residueField_of_isLocalization`). The transcendence degree of
`κ(v)` over `κ(O)` is at most that of `F` over `K`, which is `1`. If it were `0`, then `𝒳` would be
quasi-finite over `O` at the generic point of the component, and hence at its own generic point, by
Zariski's main theorem; so `F` would be finite over `K`. -/
theorem NormalModel.isFunctionField_residueField [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) {v : ValuationSubring F}
    (hv : v.comap (algebraMap K F) = O) {ξ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation η v ξ) :
    letI := FundamentalInequality.residueAlgebra hv
    TauCeti.IsFunctionField (ResidueField O) (ResidueField v) := by
  obtain ⟨-, φ, hφ, rfl, hiso⟩ := h
  have hφO := 𝒳.comp_hom_eq η hv hφ
  have hloc := FundamentalInequality.isLocalHom_toMap hv
  let : Algebra O v := (FundamentalInequality.toMap hv).toAlgebra
  have : IsLocalHom (algebraMap O v) := hloc
  let : Algebra O F := ((algebraMap K F).comp (algebraMap O K)).toAlgebra
  have : IsScalarTower O K F := .of_algebraMap_eq' rfl
  have : IsScalarTower O v F := .of_algebraMap_eq' rfl
  have key := NormalModelStalk.isFunctionField_residueField_of_isIso_stalkMap (K := K) (F := F)
    𝒳.sch.hom φ hφO (X.isFunctionField_of_flat_mono η hη).trdeg_eq_one
  -- the two algebra structures on `κ(v)` agree
  have e : (inferInstance : Algebra (ResidueField O) (ResidueField v)) =
      FundamentalInequality.residueAlgebra hv := Algebra.algebra_ext _ _ fun r => by
    obtain ⟨o, rfl⟩ := residue_surjective r
    exact (FundamentalInequality.residueAlgebra_algebraMap_residue hv o).symm
  rw [← e]
  exact key

/-- A valuation is the valuation of at most one component. -/
theorem NormalModel.eq_of_isComponentValuation (𝒳 : X.NormalModel O) (η : SAV.spec K F ⟶ X.toOver)
    {v : ValuationSubring F} (hv : v.comap (algebraMap K F) = O) {ξ ξ' : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation η v ξ) (h' : 𝒳.IsComponentValuation η v ξ') : ξ = ξ' := by
  obtain ⟨-, φ, hφ, rfl, -⟩ := h
  obtain ⟨-, φ', hφ', rfl, -⟩ := h'
  have : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap v F))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap v F)).mpr
      (((RingHom.injective_iff_ker_eq_bot (algebraMap v F)).mp Subtype.val_injective).trans_le
        bot_le)⟩
  have : φ = φ' := by
    refine ext_of_isDominant_of_isSeparated 𝒳.sch.hom ?_
      (Spec.map (CommRingCat.ofHom (algebraMap v F))) (hφ.trans hφ'.symm)
    rw [𝒳.comp_hom_eq η hv hφ, 𝒳.comp_hom_eq η hv hφ']
  rw [this]

/-- The generic point of the component of `v`, as a morphism `Spec κ(v) → 𝒳_s` over `κ`. It is a
monomorphism, since `κ(v)` is the residue field of `𝒳` at the generic point of the component. -/
theorem NormalModel.exists_hom_fibre [IsDiscreteValuationRing O] (𝒳 : X.NormalModel O)
    (η : SAV.spec K F ⟶ X.toOver) {v : ValuationSubring F} (hv : v.comap (algebraMap K F) = O)
    {ξ : 𝒳.sch.left} (h : 𝒳.IsComponentValuation η v ξ) :
    letI := FundamentalInequality.residueAlgebra hv
    ∃ y : Spec (.of (ResidueField v)) ⟶ (𝒳.fibre (algebraMap O (ResidueField O))).X,
      y ≫ (𝒳.fibre (algebraMap O (ResidueField O))).π =
        Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField v))) ∧ Mono y ∧
      (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))).base
        (y.base (closedPoint (ResidueField v))) = ξ := by
  letI := FundamentalInequality.residueAlgebra hv
  obtain ⟨-, φ, hφ, rfl, hiso⟩ := h
  have hmono : Mono φ := by
    have : IsIso (Scheme.stalkClosedPointTo φ) := by
      unfold Scheme.stalkClosedPointTo
      infer_instance
    rw [← Scheme.Spec_stalkClosedPointTo_fromSpecStalk φ]
    infer_instance
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (residue v))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hw : (Spec.map (CommRingCat.ofHom (residue v)) ≫ φ) ≫ 𝒳.sch.hom =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField v))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))) := by
    rw [Category.assoc, 𝒳.comp_hom_eq η hv hφ, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))
  let y := pullback.lift _ _ hw
  have hfst : y ≫ i = Spec.map (CommRingCat.ofHom (residue v)) ≫ φ := pullback.lift_fst _ _ hw
  have : Mono (y ≫ i) := hfst ▸ mono_comp _ _
  exact ⟨y, pullback.lift_snd _ _ hw, mono_of_mono y i,
    (congrArg (fun f => f.base (closedPoint (ResidueField v))) hfst).trans
      (congrArg φ.base (comap_closedPoint (residue v)))⟩

/-- (N1b.3b of the split of S1, #1977.) A point `y` of the special fibre of a normal model is the
generic point of a component if and only if it is not a closed point. This uses that each component
has dimension `1` (Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford, 2002, §4.4,
Proposition 4.16). See manuscript Lemma 4.1 (§4, `splitlocal.tex`, lines 125–134).

Choose a component point `ξ` specializing to `y`. By N6.1 and N6.2 its residue field is a function
field of one variable. Thus `isClosed_iff_ne_of_functionFieldPoint` shows that `y` is closed in
the special fibre exactly when `y ≠ ξ`. The fibre inclusion is a closed immersion, so the same
holds in the model. -/
theorem NormalModel.isComponentPoint_iff_not_isClosed [IsDiscreteValuationRing O]
    (𝒳 : X.NormalModel O) (y : 𝒳.sch.left) (hy : 𝒳.sch.hom.base y = closedPoint O) :
    𝒳.IsComponentPoint y ↔ ¬ IsClosed {y} := by
  obtain ⟨ξ, hξ, hξy⟩ := 𝒳.exists_isComponentPoint_specializes y hy
  have hcomp : 𝒳.IsComponentPoint y ↔ y = ξ :=
    ⟨fun h => (h.2 ξ hξ.1 hξy).symm, fun e => e.symm ▸ hξ⟩
  obtain ⟨F, _, _, η, -, hη⟩ := X.exists_curveFunctionField
  obtain ⟨v, hv, h⟩ := 𝒳.exists_isComponentValuation η hη ξ hξ
  let := FundamentalInequality.residueAlgebra hv
  have hL : TauCeti.IsFunctionField (ResidueField O) (ResidueField v) :=
    𝒳.isFunctionField_residueField η hη hv h
  obtain ⟨j, hj, hjmono, hjξ⟩ := 𝒳.exists_hom_fibre η hv h
  -- Lift the specialization to the special fibre.
  let i := pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))))
  have hcl : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O)))) :=
    IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have hi := i.isClosedEmbedding
  change i (j (closedPoint (ResidueField v))) = ξ at hjξ
  obtain ⟨z, rfl⟩ : y ∈ Set.range i := hξy.mem_closed hi.isClosed_range ⟨_, hjξ⟩
  have hz : j (closedPoint (ResidueField v)) ⤳ z :=
    hi.isInducing.specializes_iff.mp (hjξ.symm ▸ hξy)
  have hclosed := isClosed_iff_ne_of_functionFieldPoint hL _ j hj hjmono z hz
  rw [hcomp, ← hjξ, ← Set.image_singleton, ← hi.isClosed_iff_image_isClosed]
  exact hi.injective.eq_iff.trans ((not_congr hclosed).trans not_ne_iff).symm

namespace NormalModel

variable (𝒳 : X.NormalModel O)

omit [Algebra K F] in
/-- `𝒪_{𝒳,ξ} → v` is bijective, for the map `φ` of `IsComponentValuation`. -/
theorem bijective_stalkClosedPointTo {v : ValuationSubring F} (φ : Spec (.of v) ⟶ 𝒳.sch.left)
    (hφ : IsIso (φ.stalkMap (closedPoint v))) :
    Function.Bijective (Scheme.stalkClosedPointTo φ).hom := by
  have : IsIso (Scheme.stalkClosedPointTo φ) := by
    unfold Scheme.stalkClosedPointTo
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- A valuation with the same centre as a component valuation is that component valuation
(Rüth, *Models of curves and valuations*, Chapter 3, Proposition 3.9).
Both valuation rings induce the same embedding of the stalk into the function field. -/
theorem IsComponentValuation.eq_of_center
    {η : SAV.spec K F ⟶ X.toOver} {v w : ValuationSubring F} {ξ : 𝒳.sch.left}
    (hv : 𝒳.IsComponentValuation η v ξ) (l : Spec (.of w) ⟶ 𝒳.sch.left)
    (hl : Spec.map (CommRingCat.ofHom w.subtype) ≫ l = 𝒳.genericPoint η)
    (hlξ : l (closedPoint w) = ξ) : w = v := by
  obtain ⟨-, φ, hφ, hφξ, hφi⟩ := hv
  change Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ l = 𝒳.genericPoint η at hl
  have h : l (closedPoint w) = φ (closedPoint v) := hlξ.trans hφξ.symm
  let b := Scheme.stalkTo l (specializes_of_eq h)
  have hb : IsLocalHom b.hom := Scheme.isLocalHom_stalkTo l h
  have key (g : v) :
      ∃ t, (Scheme.stalkClosedPointTo φ).hom t = g ∧ ((b.hom t : w) : F) = g := by
    obtain ⟨t, rfl⟩ := (bijective_stalkClosedPointTo 𝒳 φ hφi).2 g
    have e := Scheme.stalkTo_comp_eq_of_comp_eq (hl.trans hφ.symm) (specializes_of_eq h)
      specializes_rfl
    rw [Scheme.stalkTo_rfl] at e
    exact ⟨t, rfl, congrArg (fun g => g.hom t) e⟩
  have hle : v.toSubring ≤ w.toSubring := fun g hg => by
    obtain ⟨t, -, ht⟩ := key ⟨g, hg⟩
    change ((b.hom t : w) : F) = g at ht
    exact ht ▸ (b.hom t).2
  have hdom : v.toLocalSubring ≤ w.toLocalSubring := by
    refine ⟨hle, ⟨fun g hg => ?_⟩⟩
    obtain ⟨t, rfl, ht⟩ := key g
    have hg' : IsUnit (b.hom t) := (Subtype.ext ht : b.hom t = Subring.inclusion hle _) ▸ hg
    exact (isUnit_of_map_unit b.hom t hg').map _
  exact ValuationSubring.toLocalSubring_injective
    ((ValuationSubring.isMax_toLocalSubring v).eq_of_le hdom).symm

end NormalModel

/-- (N1b.3c of the split of S1, #1977.) Let `c : 𝒳 → 𝒴` be a morphism of normal models of the same
curve that is the identity on generic points. If `c` maps the generic point `ζ` of a component of
the special fibre of `𝒳` to the generic point of a component of that of `𝒴`, then both components
have the same valuation.

Proof. Let `v` be the valuation of `ζ`, and `v'` that of `c(ζ)` (`exists_isComponentValuation`).
Then `c` gives a local homomorphism `v' = 𝒪_{𝒴,c(ζ)} → 𝒪_{𝒳,ζ} = v` that is the identity on `F`. So
`v'` is dominated by `v`, and valuation rings are maximal for domination (H. Matsumura, *Commutative
Ring Theory*, Cambridge, 1986, §10): if `x ∈ v` were not in `v'`, then `x⁻¹`
would be in the maximal ideal of `v'`, hence in that of `v`. -/
theorem NormalModel.isComponentValuation_of_hom [IsDiscreteValuationRing O] {𝒳 𝒴 : X.NormalModel O}
    (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) (c : 𝒳.sch ⟶ 𝒴.sch)
    (hc : 𝒳.genericPoint η ≫ c.left = 𝒴.genericPoint η) {v : ValuationSubring F} {ζ : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation η v ζ) (hζ : 𝒴.IsComponentPoint (c.left.base ζ)) :
    𝒴.IsComponentValuation η v (c.left.base ζ) := by
  obtain ⟨-, φ, hφ, rfl, -⟩ := h
  obtain ⟨v', -, hv'⟩ := 𝒴.exists_isComponentValuation η hη _ hζ
  have he : v = v' := hv'.eq_of_center 𝒴 (φ ≫ c.left) (by
    change Spec.map (CommRingCat.ofHom (algebraMap v F)) ≫ φ ≫ c.left = 𝒴.genericPoint η
    rw [← Category.assoc, hφ, hc]) rfl
  exact he.symm ▸ hv'

end SectionConjecture.SmoothProjCurve
