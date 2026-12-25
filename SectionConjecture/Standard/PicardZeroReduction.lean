import SectionConjecture.Standard.GoodReductionDual
import SectionConjecture.Standard.InertiaFieldRing
import SectionConjecture.Standard.NeronOggShafarevich
import SectionConjecture.Standard.RelativeJacobian
import SectionConjecture.Standard.RelativeJacobianHenselian
import SectionConjecture.AbelianVarieties.GoodModelBaseChange
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth

/-!
# Good reduction of the Albanese variety of a curve

Let `X` be a curve over `k` with a good model `𝒳` over a discrete valuation ring `O`.

* `SmoothProjCurve.GoodModel.nonempty_point_of_henselian`: if `O` is henselian with separably
  closed residue field, `X` has a rational point.
* `SmoothProjCurve.GoodModel.hasGoodReduction_of_isAlbanese`: if `X` has a rational point, its
  Albanese variety has good reduction; it is the generic fibre of the relative Jacobian of `𝒳`.
* `Standard.hasGoodReduction_of_baseChange_le_fixedField`: good reduction descends from an
  extension fixed by inertia (Néron–Ogg–Shafarevich).
* `SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese`: an abelian variety that is
  an Albanese variety of `X` over every extension with a point has good reduction. Over the
  inertia field of `O` (`Standard.inertiaField`), whose valuation ring is a strictly henselian
  discrete valuation ring, `X` has a point; the three results above then apply.
-/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard

open IsLocalRing
open scoped Pointwise

variable {k : Type} [Field k]

/-- **Good reduction descends from an extension fixed by inertia.** Let `O` be a discrete
valuation ring of `k`, `W` a valuation subring of an algebraic closure `Ω` of `k` lying over `O`,
and `L` an intermediate field fixed by the inertia group of `W` over `k`, such that `W ∩ L` is a
discrete valuation ring. If `A_L` has good reduction over `W ∩ L`, then `A` has good reduction
over `O`. This follows from the Néron–Ogg–Shafarevich criterion
(`hasGoodReduction_of_inertia_fixes_torsion`, `inertia_fixes_torsion_of_hasGoodReduction`):
the inertia group of `W` over `k` fixes `L`, so it lies in the inertia group of `W` over `L`. -/
theorem hasGoodReduction_of_baseChange_le_fixedField (O : ValuationSubring k)
    [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    (W : ValuationSubring Ω) (hW : W.comap (algebraMap k Ω) = O) {L : IntermediateField k Ω}
    (hL : L ≤ IntermediateField.fixedField
      ((W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype))
    [IsDiscreteValuationRing (W.comap (algebraMap L Ω))] (A : SAV.AbVar k)
    (h : (A.baseChange L).HasGoodReduction (W.comap (algebraMap L Ω))) :
    A.HasGoodReduction O := by
  set O' := W.comap (algebraMap L Ω)
  obtain ⟨ℓ, hℓ, hℓO, hℓO'⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ResidueField O) ≠ 0 ∧
      (ℓ : ResidueField O') ≠ 0 := by
    obtain ⟨ℓ, hge, hℓ⟩ :=
      Nat.exists_infinite_primes (ringChar (ResidueField O) + ringChar (ResidueField O') + 1)
    refine ⟨ℓ, hℓ, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [CharP.cast_eq_zero_iff (ResidueField O) (ringChar (ResidueField O))] at h0
      rcases (Nat.dvd_prime hℓ).1 h0 with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · omega
    · rw [CharP.cast_eq_zero_iff (ResidueField O') (ringChar (ResidueField O'))] at h0
      rcases (Nat.dvd_prime hℓ).1 h0 with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · omega
  have : IsAlgClosure L Ω :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) L⟩
  refine hasGoodReduction_of_inertia_fixes_torsion O W hW A ℓ hℓ hℓO ?_
  intro τ hτW hτI n x hx
  -- `τ` lies in the inertia group of `W` over `k`, so it fixes `L`.
  have hdec : τ ∈ W.decompositionSubgroup k := by
    refine MulAction.mem_stabilizer_iff.mpr (ValuationSubring.ext _ _ fun y ↦ ?_)
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hτW, AlgEquiv.smul_def,
      AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  let σ : W.decompositionSubgroup k := ⟨τ, hdec⟩
  have hin : σ ∈ W.inertiaSubgroup k := by
    refine MonoidHom.mem_ker.mpr (RingEquiv.ext fun r ↦ ?_)
    obtain ⟨z, rfl⟩ := residue_surjective r
    change residue W (σ • z) = residue W z
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hτI z z.2
  have hτI' : τ ∈ (W.inertiaSubgroup k).map (W.decompositionSubgroup k).subtype :=
    Subgroup.mem_map.mpr ⟨_, hin, rfl⟩
  have hτL (y : L) : τ y = y := (IntermediateField.mem_fixedField_iff _ _).mp (hL y.2) τ hτI'
  let τ' : Ω ≃ₐ[L] Ω := { τ.toRingEquiv with commutes' := hτL }
  have key := inertia_fixes_torsion_of_hasGoodReduction O' W rfl (A.baseChange L) h ℓ hℓ hℓO'
    τ' hτW hτI n (AV.toBaseChange A x) (by rw [← map_nsmul, hx, map_zero])
  have hτ' : (τ' : Ω →ₐ[L] Ω).restrictScalars k = τ := AlgHom.ext fun _ ↦ rfl
  rw [AV.map_toBaseChange, hτ'] at key
  exact AV.toBaseChange_injective A key

end SectionConjecture.Standard

namespace SectionConjecture.SmoothProjCurve.GoodModel

variable {k : Type} [Field k] {X : SmoothProjCurve k} {O : ValuationSubring k}

/-- **A rational point from a good model over a strictly henselian base.** If `O` is a henselian
valuation ring with separably closed residue field, a curve with a good model `𝒳` over `O` has a
rational point: `𝒳 → Spec O` is surjective, being geometrically connected, and smooth, so it has
a section by Hensel's lemma (`Hensel.smooth_strict_lift`). -/
theorem nonempty_point_of_henselian (𝒳 : X.GoodModel O) [HenselianLocalRing O]
    [IsSepClosed (IsLocalRing.ResidueField O)] :
    Nonempty (𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) := by
  have : OAI.NumberTheory.Transcendence.StrictHenselian O :=
    { toHenselianLocalRing := inferInstance, sepClosed := inferInstance }
  obtain ⟨s, hs⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_strict_lift 𝒳.sch.hom (𝟙 _)
    (𝒳.sch.hom.surjective _)
  let y : 𝟙_ (Over (Spec (.of k))) ⟶ (genericFibre O).obj 𝒳.sch :=
    Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap O k)) ≫ s) (𝟙 _)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])) (pullback.lift_snd _ _ _)
  exact ⟨y ≫ 𝒳.generic.hom⟩

/-- **The Albanese variety of a curve with a good model and a rational point has good
reduction.** Let `X` have a good model `𝒳` over a henselian discrete valuation ring `O` with
algebraically closed residue field, and a rational point `x`. Then an Albanese variety `J` of
`(X, x)` has good reduction over `O`. The generic fibre of the relative Jacobian `𝒥` of `𝒳`
(`exists_relativeJacobian_of_henselian`) is isomorphic, as a
scheme, to an Albanese variety `P` of `(X, x)`. After a translation this isomorphism preserves
the identities, so it is an isomorphism of group schemes by rigidity (`isMonHom_of_one_hom`),
and `P ≅ J` by the uniqueness of Albanese varieties. -/
theorem hasGoodReduction_of_isAlbanese [IsDiscreteValuationRing O] [HenselianLocalRing O]
    [IsAlgClosed (IsLocalRing.ResidueField O)] (𝒳 : X.GoodModel O)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) {J : AbelianVariety k} {a : X.toOver ⟶ J.toOver}
    (ha : AbelianVariety.IsAlbanese x a) : (ofTC J).HasGoodReduction O := by
  obtain ⟨𝒥, _, _, _, _, _, b, P, i, -, -, hgen, -⟩ := 𝒳.exists_relativeJacobian_of_henselian x
  have hP := isAlbanese_iso_comp 𝒳.generic.symm rfl (hgen (x ≫ 𝒳.generic.inv))
  -- The translate of `i` preserving identities is a homomorphism, by rigidity.
  let c : 𝟙_ (Over (Spec (.of k))) ⟶ P.toOver := η[(genericFibre O).obj 𝒥] ≫ i.hom
  let e : (genericFibre O).obj 𝒥 ≅ P.toOver := i ≪≫ (GrpObj.mulRight c).symm
  have : IsProper ((genericFibre O).obj 𝒥).hom :=
    inferInstanceAs (IsProper (pullback.snd 𝒥.hom _))
  have hc : η[P.toOver] ≫ (GrpObj.mulRight c).hom = c := by
    rw [GrpObj.mulRight_hom, comp_lift_assoc, Category.comp_id, ← Category.assoc,
      toUnit_unique (η[P.toOver] ≫ toUnit _) (𝟙 _), Category.id_comp,
      ← Category.id_comp η[P.toOver], MonObj.lift_comp_one_left]
  have : IsMonHom e.symm.hom := by
    refine isMonHom_of_one_hom e.inv ?_
    change η[P.toOver] ≫ (GrpObj.mulRight c).hom ≫ i.inv = _
    rw [reassoc_of% hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : IsMonHom e.hom := inferInstanceAs (IsMonHom e.symm.inv)
  exact ⟨SAV.AbVar.GoodModel.ofTCIso { sch := 𝒥, generic := e, isMonHom_generic := this }
    (ha.uniqueUpToIso hP).symm⟩

/-- **An Albanese variety of a curve with good reduction has good reduction.** Let `X` have a
good model `𝒳` over a discrete valuation ring `O`, and let `J` be an abelian variety over `k`
such that, over every extension `L / k` and at every `L`-point of `X`, `J_L` is an Albanese
variety of `X_L`. Then `J` has good reduction over `O`.

Over the inertia field `T` of a valuation `W` of `k̄` over `O`, the valuation ring `W ∩ T` is a
henselian discrete valuation ring with separably closed residue field
(`Standard.henselianLocalRing_inertiaField`, `Standard.isDiscreteValuationRing_inertiaField`).
So `X` has a `T`-point (`nonempty_point_of_henselian`), `J_T` has good reduction over `W ∩ T`
(`hasGoodReduction_of_isAlbanese`), and good reduction descends to `O`
(`Standard.hasGoodReduction_of_baseChange_le_fixedField`).

The residue field of `O` is assumed perfect. Then the residue field of `W ∩ T` is algebraically
closed (`Standard.isAlgClosed_residueField_inertiaField`), which the construction of the relative
Picard scheme over `W ∩ T` from the special fibre needs. Where this is used, the residue fields
are finite. -/
theorem hasGoodReduction_of_forall_isAlbanese [IsDiscreteValuationRing O]
    [PerfectField (IsLocalRing.ResidueField O)] (𝒳 : X.GoodModel O)
    {J : AbelianVariety k} (hJ : ∀ (L : Type) [Field L] [Algebra k L] (x : X.Point L),
      ∃ a : X.baseChange L ⟶ (J.baseChange L).toOver, AbelianVariety.IsAlbanese x a) :
    (ofTC J).HasGoodReduction O := by
  let Ω := AlgebraicClosure k
  obtain ⟨W, hW⟩ := OAI.RingTheory.LogValuation.exists_subring_extension O (algebraMap k Ω)
  have : IsDiscreteValuationRing (W.comap (algebraMap k Ω)) := by
    rw [hW]
    infer_instance
  let T := Standard.inertiaField k W
  have := Standard.isDiscreteValuationRing_inertiaField k W
  obtain ⟨_, _⟩ := Standard.henselianLocalRing_inertiaField k W
  have : PerfectField (IsLocalRing.ResidueField (W.comap (algebraMap k Ω))) := by
    rw [hW]
    infer_instance
  have := Standard.isAlgClosed_residueField_inertiaField k W
  have hT : (W.comap (algebraMap T Ω)).comap (algebraMap k T) = O := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hW]
  let 𝒳' := 𝒳.baseChange (algebraMap k T) hT (X.baseChangeCurve T) (Iso.refl _)
  obtain ⟨x⟩ := 𝒳'.nonempty_point_of_henselian
  obtain ⟨a, ha⟩ := hJ T x
  exact Standard.hasGoodReduction_of_baseChange_le_fixedField O W hW inf_le_left (ofTC J)
    (𝒳'.hasGoodReduction_of_isAlbanese x ha)

end SectionConjecture.SmoothProjCurve.GoodModel
