import SectionConjecture.PartI.InertiaModel
import SectionConjecture.Standard.StrictInertia
import SectionConjecture.Standard.CoverSpecialization.Main
import SectionConjecture.Standard.GaloisCurveCover
import SectionConjecture.Standard.GeomFieldGalois
import SectionConjecture.Standard.GeometricMonodromy
import SectionConjecture.Standard.LocalCoverField
import SectionConjecture.Standard.EtaleInertia

/-!
# Inputs for extending geometric covers to good models

Three standard results used to extend a pointed Galois `p`-cover of the geometric generic
fibre of a curve to its good model over the inertia ring (draft §5, `splitglobal.tex`
l.103–108):
* the Galois covers of `X_{K̄}` attached to open normal subgroups of the geometric
  fundamental group (A. Grothendieck, *SGA 1*, Exp. V, Prop. 8.2);
* the valuation ring of the inertia field is a strictly henselian local ring;
* specialization of finite étale torsors of order invertible on the base (*SGA 1*, Exp. X,
  Cor. 3.9).

The last is proved in `CoverSpecialization/`, from the finite étale covers of proper schemes over
henselian rings and purity of the branch locus. The first is proved from the field of the open
normal subgroup (`exists_galoisField_of_openNormalSubgroup`) and two standard results on Galois
covers of curves (`Standard/GaloisCurveCover.lean`).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Pointwise

section GeometricCover

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The geometric generic point `Spec Ω → X_{K̄}` of the curve `X` induced by the generic
point `ηX` and the inclusion `K̄ ⊆ Ω`. -/
def geometricGenericPoint (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) :
    Spec (.of (Ω F)) ⟶ (X.baseChange (Kbar K F)).left :=
  pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap F (Ω F))) ≫ ηX.left)
    (Spec.map (CommRingCat.ofHom (algebraMap (Kbar K F) (Ω F)))) (by
      rw [Category.assoc, Over.w ηX]
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])

/-- The compositum `K̄ · F ⊆ Ω` of `constantCompositum`, through which the generic point of
`X_{K̄}` is defined (`baseChangeGenericPoint`), is `geomField K F`. -/
theorem constantCompositum_eq_geomField [CharZero F] :
    constantCompositum (Kbar K F) (IsScalarTower.toAlgHom K F (Ω F)) = geomField K F := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) fun x hx ↦ ?_
  · rintro _ ⟨y, rfl⟩
    exact (GeometricTower.base K F).algebraMap_mem y
  let L : IntermediateField F (Ω F) :=
    Subfield.toIntermediateField
      (constantCompositum (Kbar K F) (IsScalarTower.toAlgHom K F (Ω F))).toSubfield
      fun y ↦ IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
  have hle : GeometricTower.base K F ≤ L := by
    rw [GeometricTower.base_eq_adjoin]
    refine IntermediateField.adjoin_le_iff.mpr fun c hc ↦ ?_
    exact (constantCompositum (Kbar K F) (IsScalarTower.toAlgHom K F (Ω F))).algebraMap_mem ⟨c, hc⟩
  exact hle (show x ∈ GeometricTower.base K F from hx)

/-- The geometric generic point of `X_{K̄}` factors through its generic point
`Spec (K̄ · F) → X_{K̄}` (`baseChangeGenericPoint`). -/
theorem geometricGenericPoint_eq (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) :
    geometricGenericPoint X ηX = Spec.map (CommRingCat.ofHom (algebraMap
      (constantCompositum (Kbar K F) (IsScalarTower.toAlgHom K F (Ω F))) (Ω F))) ≫
      (baseChangeGenericPoint (Kbar K F) (IsScalarTower.toAlgHom K F (Ω F)) ηX).left := by
  let j := IsScalarTower.toAlgHom K F (Ω F)
  let t := compositumTensorMap (Kbar K F) j
  change _ = Spec.map _ ≫ Spec.map (CommRingCat.ofHom t.toRingHom) ≫
    ConstantExtension.tensorToBaseChange ηX
  apply pullback.hom_ext
  · rw [geometricGenericPoint, pullback.lift_fst]
    simp only [Category.assoc, ConstantExtension.tensorToBaseChange, Over.pullback_map_left,
      pullback.lift_fst, SAV.spec, Over.mk_hom, pullbackSymmetry_hom_comp_fst_assoc,
      pullbackSpecIso_inv_snd_assoc]
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    refine congrArg (fun f ↦ Spec.map f ≫ ηX.left) ?_
    ext x
    change algebraMap F (Ω F) x = algebraMap (Kbar K F) (Ω F) 1 * j x
    rw [map_one, one_mul]
    rfl
  · rw [geometricGenericPoint, pullback.lift_snd]
    have h := ConstantExtension.tensorToBaseChange_over (k := Kbar K F) ηX
    simp only [Category.assoc]
    rw [show ConstantExtension.tensorToBaseChange ηX ≫ pullback.snd X.toOver.hom
        (Spec.map (CommRingCat.ofHom (algebraMap K (Kbar K F)))) = _ from h]
    simp only [SAV.spec, Over.mk_hom]
    rw [← Spec.map_comp, ← Spec.map_comp]
    refine congrArg Spec.map ?_
    ext x
    change algebraMap (Kbar K F) (Ω F) x = algebraMap (Kbar K F) (Ω F) x * j 1
    rw [map_one, mul_one]

/-- **The field of an open normal subgroup of `Δ_X`** (SGA 1, Exp. V, Prop. 8.2, its
Galois-theoretic part). Let `F` be a curve function field over `K`, `B = F K̄ ⊆ Ω` the function
field of `X_{K̄}` (`geomField`) and `U` an open normal subgroup of `Δ_X = (pi1Res K F).ker`. Let
`N ⊆ Ω` be the fixed field of the preimage of `U` in `Gal(Ω/B)`. Then:
* `N` is a finite Galois extension of `B` and a curve function field over `K̄`;
* `Δ_X/U ≅ Gal(N/B)`, where the class of `σ ∈ Gal(Ω/F)` with `σ|_{K̄} = 1` acts on `N` as `σ`;
* `N/B` is unramified with trivial residue field extensions: an element of `Gal(N/B)` that fixes a
  nontrivial valuation ring of `N` containing `K̄` is the identity.

Proof. `Gal(Ω/B) → Δ_X` is surjective (`toGeomPi1_surjective`) with kernel `inertiaKernel K F`
(which acts trivially on `K̄`, `inertiaKernel_le_ker_res`). The preimage `H` of `U` is open and
normal in `Gal(Ω/B)`, so its fixed field `N` is finite Galois over `B` with group
`Gal(Ω/B)/H ≅ Δ_X/U` (`InfiniteGalois.fixingSubgroup_fixedField`). As `H` contains the inertia
groups, `N` is fixed by them; the stabilizer in `Gal(Ω/B)` of a valuation ring of `Ω` containing
`K̄` fixes `N` (`geometric_stabilizer_fixes_compositum`), which gives the last point
(`eq_one_of_valuation_stabilizer_of_closure`). `N` is finite over the curve function field `B`
(`GeometricTower.isCurveFunctionField_base`) and `K̄` is algebraically closed.

Proof: from `geomFieldGalToGeomPi1`, `InfiniteGalois.normalAutEquivQuotient`,
`isCurveFunctionField_of_finiteDimensional_geomField` and
`eq_one_of_valuation_stabilizer_of_inertiaSet`. -/
theorem exists_galoisField_of_openNormalSubgroup [CharZero K] (hF : IsCurveFunctionField K F)
    (U : OpenNormalSubgroup (pi1Res K F).ker) :
    ∃ (N : IntermediateField (geomField K F) (Ω F)) (_ : FiniteDimensional (geomField K F) N)
      (_ : IsGalois (geomField K F) N)
      (φ : (pi1Res K F).ker ⧸ U.toSubgroup ≃* Gal(N / geomField K F)),
      IsCurveFunctionField (Kbar K F) N ∧
      (∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker) (x : N),
        ((φ (QuotientGroup.mk (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker)) x : N) : Ω F) = σ x) ∧
      ∀ V : ValuationSubring N, V ≠ ⊤ → (∀ c : Kbar K F, algebraMap (Kbar K F) N c ∈ V) →
        ∀ g : Gal(N / geomField K F), g • V = V → g = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := isGalois_geomField K F
  -- `q : Gal(Ω/B) → Δ_X/U` is onto; its kernel `H`, the preimage of `U`, is open and normal.
  let q : Gal(Ω F / geomField K F) →* (pi1Res K F).ker ⧸ U.toSubgroup :=
    (QuotientGroup.mk' U.toSubgroup).comp (geomFieldGalToGeomPi1 K F)
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective _).comp (geomFieldGalToGeomPi1_surjective K F)
  have hopen : IsOpen (q.ker : Set Gal(Ω F / geomField K F)) := by
    have h : (q.ker : Set Gal(Ω F / geomField K F)) =
        geomFieldGalToGeomPi1 K F ⁻¹' (U : Set (pi1Res K F).ker) := by
      ext σ
      exact QuotientGroup.eq_one_iff _
    rw [h]
    exact U.isOpen.preimage (continuous_geomFieldGalToGeomPi1 K F)
  let H : ClosedSubgroup Gal(Ω F / geomField K F) :=
    ⟨q.ker, Subgroup.isClosed_of_isOpen _ hopen⟩
  have : H.toSubgroup.Normal := q.normal_ker
  -- Its fixed field `N` is finite Galois over `B`, with group `Gal(Ω/B)/H ≅ Δ_X/U`.
  have hH : (IntermediateField.fixedField H.toSubgroup).fixingSubgroup = H.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional (geomField K F) (IntermediateField.fixedField H.toSubgroup) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [hH]; exact hopen)
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  refine ⟨IntermediateField.fixedField H.toSubgroup, hfin, inferInstance,
    e.symm.trans (InfiniteGalois.normalAutEquivQuotient H),
    isCurveFunctionField_of_finiteDimensional_geomField hF _, fun σ hσ x ↦ ?_,
    eq_one_of_valuation_stabilizer_of_inertiaSet hF _ fun g hg x hx ↦ ?_⟩
  · -- `[σ]` is the image of the class of `σ ∈ Gal(Ω/B)`, which acts on `N` by restriction.
    let τ := (geomFieldGalEquiv K F).symm ⟨σ, (GeometricTower.fixing_base K F).ge hσ⟩
    have hτ : (QuotientGroup.mk ⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker ⧸ U.toSubgroup) =
        e (QuotientGroup.mk τ) :=
      congrArg QuotientGroup.mk (geomFieldGalToGeomPi1_symm_apply K F σ hσ).symm
    rw [hτ, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
    exact (AlgEquiv.restrictNormal_commutes τ _ x).trans (geomFieldGalEquiv_symm_apply K F _ x)
  · -- The inertia kernel maps to `1` in `Δ_X`, so `H` contains it and it fixes `N`.
    have hgI : g ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hg)
    have hgK : (g : Pi1 K F) ∈ (pi1Res K F).ker := inertiaKernel_le_ker_res hgI
    let τ := (geomFieldGalEquiv K F).symm ⟨g, (GeometricTower.fixing_base K F).ge hgK⟩
    have h1 : geomFieldGalToGeomPi1 K F τ = 1 :=
      (geomFieldGalToGeomPi1_symm_apply K F g hgK).trans
        (Subtype.ext ((QuotientGroup.eq_one_iff g).mpr hgI))
    have hτ : τ ∈ H.toSubgroup := by
      change QuotientGroup.mk (geomFieldGalToGeomPi1 K F τ) = (1 : _ ⧸ U.toSubgroup)
      rw [h1]
      rfl
    exact (geomFieldGalEquiv_symm_apply K F _ x).symm.trans
      ((IntermediateField.mem_fixedField_iff _ _).mp hx τ hτ)

/-- The generic point `Spec (F K̄) → X_{K̄}` of `X_{K̄}`, through which the geometric generic point
factors (`geometricGenericPoint_eq`), with `F K̄` written as `geomField K F`. -/
private theorem exists_genericPoint_geomField [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) :
    ∃ ηB : SAV.spec (Kbar K F) (geomField K F) ⟶ (X.baseChangeModel (Kbar K F)).toOver,
      (Flat ηB.left ∧ Mono ηB.left) ∧
        Spec.map (CommRingCat.ofHom (algebraMap (geomField K F) (Ω F))) ≫ ηB.left =
          geometricGenericPoint X ηX := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  rw [← constantCompositum_eq_geomField]
  exact ⟨_, baseChangeGenericPoint_flat_mono _ hF _ ηX ⟨hflat, hmono⟩,
    (geometricGenericPoint_eq X ηX).symm⟩

/-- The point `Spec Ω → Spec N → P` of a model `P` of the field `N` of
`exists_galoisField_of_openNormalSubgroup`: it lies over the geometric generic point of `X_{K̄}`,
and `σ ∈ Gal(Ω/F)` with `σ|_{K̄} = 1` fixes it iff `σ` fixes `N` pointwise, iff its class is
in `U`. -/
private theorem exists_point_of_galoisField (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver)
    (U : OpenNormalSubgroup (pi1Res K F).ker) (N : IntermediateField (geomField K F) (Ω F))
    (φ : (pi1Res K F).ker ⧸ U.toSubgroup ≃* Gal(N / geomField K F))
    (hφ : ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker) (x : N),
      ((φ (QuotientGroup.mk (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker)) x : N) : Ω F) = σ x)
    (ηB : SAV.spec (Kbar K F) (geomField K F) ⟶ (X.baseChangeModel (Kbar K F)).toOver)
    (hzB : Spec.map (CommRingCat.ofHom (algebraMap (geomField K F) (Ω F))) ≫ ηB.left =
      geometricGenericPoint X ηX)
    (P : SmoothProjCurve (Kbar K F)) (ηP : SAV.spec (Kbar K F) N ⟶ P.toOver) (hPm : Mono ηP.left)
    (r : P.toOver ⟶ (X.baseChangeModel (Kbar K F)).toOver)
    (hr : ηP ≫ r = SAV.specMap (IsScalarTower.toAlgHom (Kbar K F) (geomField K F) N) ≫ ηB) :
    ∃ z : Spec (.of (Ω F)) ⟶ P.toOver.left, z ≫ r.left = geometricGenericPoint X ηX ∧
      ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker),
        galSpec σ ≫ z = z ↔ (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker) ∈ U.toSubgroup := by
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap N (Ω F))) ≫ ηP.left, ?_, fun σ hσ ↦ ?_⟩
  · rw [Category.assoc, ← Over.comp_left, hr, Over.comp_left, ← hzB, ← Category.assoc]
    congr 1
    change Spec.map (CommRingCat.ofHom (algebraMap N (Ω F))) ≫ Spec.map (CommRingCat.ofHom
      (IsScalarTower.toAlgHom (Kbar K F) (geomField K F) N).toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  · rw [← Category.assoc, cancel_mono, galSpec, ← Spec.map_comp, Spec.map_inj,
      ← QuotientGroup.eq_one_iff, ← φ.map_eq_one_iff]
    constructor
    · intro h
      refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
      rw [hφ]
      exact congrArg (fun f : CommRingCat.of N ⟶ CommRingCat.of (Ω F) ↦ f x) h
    · intro h
      ext x
      change σ x = x
      rw [← hφ σ hσ, h]
      rfl

set_option maxHeartbeats 400000 in
/-- **Standard result.** Galois covers of the geometric generic fibre attached to open normal
subgroups of the geometric fundamental group (needs further decomposition).

Let `X/K` be a smooth projective curve with function field `F` and generic point `ηX`, and let
`U` be an open normal subgroup of `Δ_X = (pi1Res K F).ker`. Then there is a connected Galois
finite étale cover `P → X_{K̄}` with group `Δ_X / U`, written as a torsor: the action map
`∐_{g} P → P ×_{X_{K̄}} P`, `x ↦ (g • x, x)` on the `g`-th summand, is an isomorphism. Moreover
`P` has a point over the geometric generic point whose stabilizer in the geometric part of
`Gal(Ω / F)` is the preimage of `U`.

Sources: A. Grothendieck, *SGA 1*, Exp. V, Prop. 8.2, and the Stacks Project,
Proposition 58.11.3 (Tag 0BQM): for the normal integral scheme `X_{K̄}` with function field
`F K̄`, `π₁(X_{K̄})` is the Galois group of the maximal extension of `F K̄` in `Ω` unramified over
`X_{K̄}`, which is `Δ_X` (all places of `F K̄ / K̄` are centred on the proper curve `X_{K̄}`). The
cover is the normalization of `X_{K̄}` in the fixed field `M` of the preimage of `U`, its group
is `Gal(M / F K̄) ≅ Δ_X / U`, and the point is induced by `M ⊆ Ω`. For Galois objects as
torsors see *SGA 1*, Exp. V, §2–§4, and the Stacks Project, Section 58.3 (Tag 0BMQ).

Searched this project, Mathlib, TauCeti, openai/math and `pi1`: `pi1` has the Galois category
of finite étale covers, but nothing relates it to the Galois-theoretic group `Pi1 K F`. -/
theorem exists_galoisCover_of_openNormalSubgroup [CharZero K] (hF : IsCurveFunctionField K F)
    (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left)
    (hmono : Mono ηX.left) (U : OpenNormalSubgroup (pi1Res K F).ker) :
    ∃ (P : Scheme.{0}) (r : P ⟶ (X.baseChange (Kbar K F)).left) (_ : IsFinite r) (_ : Etale r)
      (a : (pi1Res K F).ker ⧸ U.toSubgroup → (P ⟶ P)) (ha : ∀ g, a g ≫ r = r),
      a 1 = 𝟙 P ∧ (∀ g h, a (g * h) = a h ≫ a g) ∧
      IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) :
        (∐ fun _ : (pi1Res K F).ker ⧸ U.toSubgroup ↦ P) ⟶ pullback r r) ∧
      ∃ z : Spec (.of (Ω F)) ⟶ P, z ≫ r = geometricGenericPoint X ηX ∧
        ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker),
          galSpec σ ≫ z = z ↔ (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker) ∈ U.toSubgroup := by
  classical
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  -- The field `N` of `U` over `B = F K̄`, with `Δ_X/U ≅ Gal(N/B)`.
  obtain ⟨N, _, _, φ, hN, hφ, hfree⟩ := exists_galoisField_of_openNormalSubgroup hF U
  -- `X_{K̄}` and its generic point `Spec B → X_{K̄}`.
  obtain ⟨ηB, hηB, hzB⟩ := exists_genericPoint_geomField hF X ηX hflat hmono
  -- The model `P` of `N` and the morphism of models `r : P → X_{K̄}`, finite and étale.
  obtain ⟨P, ηP, hPf, hPm⟩ := hN.exists_smoothProjCurve
  have hP : Flat ηP.left ∧ Mono ηP.left := ⟨hPf, hPm⟩
  obtain ⟨r, hr, -⟩ := exists_unique_model_hom P _ ηP hP ηB hηB
    (IsScalarTower.toAlgHom (Kbar K F) (geomField K F) N)
  obtain ⟨hfin, het⟩ := isFinite_etale_of_free _ P ηB hηB ηP hP r hr hfree
  -- `Gal(N/B)` acts on `P` over `X_{K̄}`; `g ∈ Δ_X/U` acts by `φ(g)⁻¹`.
  obtain ⟨m, hm, hm₁, hmul, hmr⟩ := exists_galoisAction_model _ P ηB hηB ηP hP r hr
  obtain ⟨e, he⟩ : ∃ e : (pi1Res K F).ker ⧸ U.toSubgroup ≃ Gal(N / geomField K F),
      ∀ g, e g = φ g⁻¹ := ⟨(Equiv.inv _).trans φ.toEquiv, fun _ ↦ rfl⟩
  have ha (g : (pi1Res K F).ker ⧸ U.toSubgroup) : (m (e g)).left ≫ r.left = r.left := by
    rw [← Over.comp_left, hmr]
  refine ⟨P.toOver.left, r.left, hfin, het, fun g ↦ (m (e g)).left, ha, ?_, fun g h ↦ ?_, ?_, ?_⟩
  · change (m (e 1)).left = _
    rw [he, inv_one, map_one, hm₁]
    rfl
  · change (m (e (g * h))).left = (m (e h)).left ≫ (m (e g)).left
    rw [he, he, he, mul_inv_rev, map_mul, hmul]
    rfl
  · have := hfin
    have := het
    exact isIso_sigmaDesc_of_galois _ P ηB hηB ηP hP r hr e (fun g ↦ (m (e g)).left) ha
      fun g ↦ by rw [← Over.comp_left, hm, Over.comp_left]
  · exact exists_point_of_galoisField X ηX U N φ hφ ηB hzB P ηP hPm r hr

end GeometricCover

section InertiaField

variable (K : Type) {C : Type} [Field K] [Field C] [Algebra K C] (W : ValuationSubring C)

local notation "I" => Subgroup.map
  (Subgroup.subtype (_root_.ValuationSubring.decompositionSubgroup K W))
  (_root_.ValuationSubring.inertiaSubgroup K W)

/-- **Standard result.** The valuation ring of the inertia field is strictly henselian.

Let `C` be an algebraic closure of a field `K` of characteristic zero, `W` a valuation ring of
`C`, and `T = C^{I_W}` the inertia field of `W` over `K`. Then `W ∩ T` is a henselian local
ring with separably closed residue field: it is the strict henselization of `W ∩ K`. (When `W`
is trivial, `T = C` and `W ∩ T = C`.)

Sources: A. J. Engler and A. Prestel, *Valued Fields*, Springer 2005, Ch. 5, ramification
theory: the decomposition field of `W` is the henselization of `W ∩ K`, and the residue field
of the inertia field is the separable closure of the residue field of `W ∩ K`. For a discrete
valuation ring `W ∩ K` this is its strict henselization (J.-P. Serre, *Local Fields*, Ch. III,
§5).

Searched this project, Mathlib, TauCeti and openai/math: Mathlib has decomposition and inertia
subgroups of valuation subrings and henselian local rings, but not this. -/
theorem exists_henselianLocalRing_inertiaField [CharZero K] [IsAlgClosure K C] :
    ∃ _ : HenselianLocalRing ((IntermediateField.fixedField I).toSubalgebra.toSubring.comap
        W.subtype),
      IsSepClosed (IsLocalRing.ResidueField
        ((IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype)) := by
  let R := (IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype
  have : IsAlgClosed C := IsAlgClosure.isAlgClosed K
  have hunit := Inertia.unit_of_intersection W (IntermediateField.fixedField I)
  have : IsLocalRing R := R.isLocalRing_of_unit hunit
  have : IsLocalHom R.subtype := ⟨fun x ↦ hunit x x.property⟩
  have : IsAlgClosed (IsLocalRing.ResidueField W) := (OAI.NumberTheory.Transcendence.Deep.aic_val W).residueField
  obtain ⟨hh, hs⟩ := Inertia.strict_of_lifts R (Inertia.lifts_inertia K W)
  exact ⟨hh, hs⟩

end InertiaField

section Specialization

/-- **Standard result.** Specialization of finite étale torsors of order invertible on the base.

Let `A` be a henselian local ring with separably closed residue field, `L` an algebraically
closed field with a ring map `A → L`, and `𝒴 → Spec A` smooth and proper with geometrically
connected fibres. Let `T = 𝒴 ×_A L` be the geometric fibre, and `P → T` a finite étale torsor
under a finite group `G` whose order is invertible in `A`: the action map
`∐_{g} P → P ×_T P`, `x ↦ (g • x, x)` on the `g`-th summand, is an isomorphism. Then `P` is
the base change of a finite étale cover `Y → 𝒴`.

Sources: A. Grothendieck, *SGA 1*, Exp. X, Thm. 3.8 and Cor. 3.9, and the Stacks Project,
Theorem 58.30.3 in Section 58.30 (Tag 0BUQ): for the specialization from the image of
`Spec L` to the closed point, `π₁(T) → π₁(𝒴_{s̄})` is surjective and an isomorphism on maximal
prime-to-residue-characteristic quotients. The monodromy of `P` embeds into `G`, so it factors
through `π₁(𝒴_{s̄})`. Finite étale covers of `𝒴` and of its closed fibre agree since `A` is
henselian (*SGA 1*, Exp. X, Thm. 2.1; Stacks Project, Lemma 58.9.1, Tag 0A48), and enlarging
an algebraically closed field does not change finite étale covers of a proper scheme (Stacks
Project, Lemma 58.9.3, Tag 0A49).

The proof is in `CoverSpecialization/`. It extends the torsor over a valuation ring which dominates
the image of `A` and uses two standard results: finite étale covers of a proper scheme over a
henselian local ring and of its closed fibre agree
(`exists_finiteEtale_isPullback_of_closedFiber`), and purity of the branch locus
(`exists_finiteEtale_isPullback_of_codim_two`). -/
theorem exists_finiteEtale_isPullback_of_torsor {A L : Type} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] [Field L] [IsAlgClosed L] (φ : A →+* L)
    {𝒴 T P : Scheme.{0}} (f : 𝒴 ⟶ Spec (.of A)) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (i : T ⟶ 𝒴) (π : T ⟶ Spec (.of L))
    (hT : IsPullback i π f (Spec.map (CommRingCat.ofHom φ)))
    (G : Type) [Group G] [Finite G] (hG : IsUnit (Nat.card G : A))
    (r : P ⟶ T) [IsFinite r] [Etale r] (a : G → (P ⟶ P)) (ha : ∀ g, a g ≫ r = r)
    (ha₁ : a 1 = 𝟙 P) (ha₂ : ∀ g h, a (g * h) = a h ≫ a g)
    (hiso : IsIso (Sigma.desc fun g ↦ pullback.lift (a g) (𝟙 P) (by rw [ha g, Category.id_comp]) :
      (∐ fun _ : G ↦ P) ⟶ pullback r r)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ 𝒴) (_ : IsFinite q) (_ : Etale q) (j : P ⟶ Y),
      IsPullback j r q i :=
  CoverSpecialization.extends_of_isTorsorAction φ f i π hT hG r (.of_isIso ha ha₁ ha₂ hiso)

end Specialization

end SectionConjecture.Standard
