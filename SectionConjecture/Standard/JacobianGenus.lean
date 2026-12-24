import OAI.NumberTheory.Transcendence.ToposInterop.SheafCohomology
import OAI.NumberTheory.Transcendence.TopSite.Coverage
import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PrincipalParts.RepartitionCohomology
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.EulerCharacteristic
import TauCeti.FieldTheory.FunctionField.Differential.Dimension
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.NumberTheory.Transcendence.Geo.QC.Free
import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.ModelPlaces
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.PartI.Defect
import SectionConjecture.Standard.AbelJacobiSystem

/-!
# The dimension of the Jacobian is the genus

`dimNat_eq_genus` proves `Standard.dimNat_jacobian_eq_genus`: the abelian variety of an
Abel–Jacobi system of a curve `X` with function field `E` has dimension the genus of `E`.

* Over a finite extension `K'` with a point, the Jacobian is Albanese, so it is isomorphic to the
  dual of the abelian part of the descended `Pic⁰` (`exists_albanese_krullDim_eq`). The Lie algebra
  of `Pic⁰` is `H¹(X_{K'}, 𝒪)` in openai/math's cohomology (`PicCore.Tangent`), which does not
  change under base change (`h_sftBaseChange`).
* openai/math's `dim H¹(X, 𝒪_X)` is Tau Ceti's (`h_eq_finrank_cohomology`, below).
* Tau Ceti's `H¹(X, 𝒪_X)` is dual to the regular Weil differentials of `k(X) ≅ E`, of dimension
  the genus (`finrank_cohomology_one_eq_genus`). This is the argument of
  `SchemeWeilDivisor.finrank_cohomology_one_sheaf_zero_eq_genus`, whose file does not build on our
  Mathlib.

## Comparison of the two cohomologies of the structure sheaf

openai/math computes `Hⁱ(X, 𝒪_X)` with Godement resolutions on its own site of opens, and
compares it with Mathlib's `Sheaf.H` (`AbSh.toSheafH`). The underlying abelian sheaf of its
structure sheaf is the one of Mathlib's, by `Scheme.secEquiv`. Scalars from the base field act
through multiplication by global sections on both sides, so the comparison is linear, and
`h_eq_finrank_cohomology` equates the two dimensions.
-/

noncomputable section

namespace SectionConjecture.JacobianGenus

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Opposite
open MonoidalCategory
open scoped ToposInterop

variable (X : Scheme.{0})

/-- The presheaf of sections of openai/math's structure sheaf is the structure presheaf,
via `Scheme.secEquiv`. -/
def presheafIso :
    (X.𝒪.self.toAbSh.toSheaf (TopSite.topology_eq X)).obj ≅
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)).obj :=
  NatIso.ofComponents (fun U => (X.secEquiv U.unop).toAddEquiv.symm.toAddCommGrpIso) (by
    intro U V i
    ext s
    apply (X.secEquiv V.unop).injective
    refine Eq.trans ?_ (X.secEquiv_res i.unop (X.fromSec U.unop s)).symm
    exact ((X.secEquiv V.unop).apply_symm_apply _).trans
      (congrArg (fun t => X.𝒪.res i.unop t) ((X.secEquiv U.unop).apply_symm_apply s).symm))

/-- openai/math's structure sheaf and Mathlib's, as sheaves of abelian groups. -/
def sheafIso :
    X.𝒪.self.toAbSh.toSheaf (TopSite.topology_eq X) ≅
      (SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (presheafIso X)

/-- openai/math's cohomology of the structure sheaf is Tau Ceti's cohomology of the unit
module. -/
def hEquiv (n : ℕ) :
    X.𝒪.self.H n ≃+ TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) n :=
  (X.𝒪.self.toAbSh.toSheafH (TopSite.topology_eq X) n).trans
    { toFun := Sheaf.H.map (sheafIso X).hom n
      invFun := Sheaf.H.map (sheafIso X).inv n
      left_inv x := by
        rw [← Sheaf.H.map_comp_apply, Iso.hom_inv_id, Sheaf.H.map_id_apply]
      right_inv x := by
        rw [← Sheaf.H.map_comp_apply, Iso.inv_hom_id, Sheaf.H.map_id_apply]
      map_add' := map_add _ }

/-- Multiplication by a scalar of the base field corresponds under `sheafIso`. -/
theorem sheafIso_comm (k : Type) [Field k] (f : X ⟶ Sp k) (a : k) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    ((TopSite X).abFunctor (TopSite.topology_eq X)).map
        (X.𝒪.self.smulEnd (f.spSections a)).ab ≫ (sheafIso X).hom =
      (sheafIso X).hom ≫ (SheafOfModules.toSheaf X.ringCatSheaf).map
        (Scheme.Modules.globalSectionsSmul _ (Scheme.Modules.baseRingToGlobalSections k X a)) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  apply (sheafToPresheaf _ _).map_injective
  ext U s
  apply (X.secEquiv U.unop).injective
  have hr : X.secEquiv U.unop (X.presheaf.map U.unop.leTop.op
      (Scheme.Modules.baseRingToGlobalSections k X a)) = f.spSec U.unop a := by
    rw [f.spSec_eq]
    rfl
  change X.secEquiv U.unop (X.fromSec U.unop _) =
    X.secEquiv U.unop (X.presheaf.map U.unop.leTop.op
      (Scheme.Modules.baseRingToGlobalSections k X a) * X.fromSec U.unop s)
  rw [map_mul, hr]
  change X.toSec U.unop (X.fromSec U.unop _) = _ * X.toSec U.unop (X.fromSec U.unop s)
  have hts (t : X.𝒪.Sec U.unop) : X.toSec U.unop (X.fromSec U.unop t) = t :=
    (X.secEquiv U.unop).apply_symm_apply t
  rw [hts, hts]
  ext x hx
  rfl

/-- `hEquiv` is linear over the base field. -/
def hLinearEquiv (k : Type) [Field k] (f : X ⟶ Sp k) (n : ℕ) :
    letI := X.𝒪.self.scalar f.spSections
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    X.𝒪.self.H n ≃ₗ[k] TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (𝟙_ X.Modules) n :=
  letI := X.𝒪.self.scalar f.spSections
  letI : X.Over (Spec (.of k)) := ⟨f⟩
  { hEquiv X n with
    map_smul' a x := by
      change hEquiv X n (a • x) = a • hEquiv X n x
      rw [← X.𝒪.self.smulEnd_H f.spSections a n x, Scheme.Modules.base_smul_cohomology,
        Scheme.Modules.cohomology_smul]
      change Sheaf.H.map (sheafIso X).hom n (X.𝒪.self.toAbSh.toSheafH (TopSite.topology_eq X) n
        ((X.𝒪.self.smulEnd (f.spSections a)).ab.H n x)) = _
      rw [AbSh.toSheafH_naturality, ← Sheaf.H.map_comp_apply, sheafIso_comm,
        Sheaf.H.map_comp_apply]
      rfl }

/-- The dimension of `Hⁿ(X, 𝒪_X)` is the same in openai/math's and in Tau Ceti's cohomology. -/
theorem h_eq_finrank_cohomology (k : Type) [Field k] (f : X ⟶ Sp k) (n : ℕ) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    X.𝒪.self.h f n = Module.finrank k
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj n) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  let := X.𝒪.self.scalar f.spSections
  exact (hLinearEquiv X k f n).finrank_eq.trans
    (Scheme.Modules.finrank_cohomology_congr k
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X) n).symm

section Genus

variable {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

/-- The genus is invariant under isomorphisms of function fields. -/
theorem genus_eq_tauCeti_of_algEquiv (t : E ≃ₐ[K] L) : genus K E = TauCeti.genus K L := by
  let e := Place.tauCetiEquiv t
  rw [genus, TauCeti.genus, sSup_range]
  refine (Finsupp.equivCongrLeft e).iSup_congr fun (D : Divisor K E) => ?_
  have hdeg : TauCeti.Divisor.degree (Finsupp.equivMapDomain e D) = D.deg := by
    simp only [TauCeti.Divisor.degree_apply, Finsupp.sum_equivMapDomain, e,
      Place.degree_tauCetiEquiv, Divisor.deg]
  have hspace : TauCeti.riemannRochSpace (Finsupp.equivMapDomain e D) =
      D.space.map t.toLinearMap := by
    ext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hx]
    have hx' : t.symm x ≠ 0 := by simpa using hx
    change _ ↔ ∃ y, (y = 0 ∨ ∀ P : Place K E, -D P ≤ P.ord y) ∧ t y = x
    constructor
    · intro h
      refine ⟨t.symm x, .inr fun P => ?_, t.apply_symm_apply x⟩
      have hord : (e P).ord x = P.ord (t.symm x) := by
        simpa using Place.ord_tauCetiEquiv t P (t.symm x)
      have := h (e P)
      rwa [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, Finsupp.equivMapDomain_apply,
        Equiv.symm_apply_apply, hord] at this
    · rintro ⟨y, hy, rfl⟩ Q
      have hy0 : y ≠ 0 := by rintro rfl; simp at hx
      obtain ⟨P, rfl⟩ := e.surjective Q
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff, Finsupp.equivMapDomain_apply,
        Equiv.symm_apply_apply]
      exact (Place.ord_tauCetiEquiv t P y).symm ▸ hy.resolve_left hy0 P
  rw [Finsupp.equivCongrLeft_apply, hdeg, TauCeti.Divisor.dim_def, hspace, Divisor.ell,
    LinearEquiv.finrank_map_eq]

end Genus

section Curve

open TauCeti.AlgebraicGeometry SchemeWeilDivisor

variable {K E : Type} [Field K] [Field E] [Algebra K E]

/-- A flat monomorphism `Spec E → Y` presents `E` as the function field of `Y` (as in
`Curves/ModelPlaces.lean`). -/
theorem exists_genericEquiv {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [Y.Over (Spec (.of K))] (η : Spec (.of E) ⟶ Y) [Flat η] [Mono η]
    (hK : η ≫ (Y ↘ Spec (.of K)) = Spec.map (CommRingCat.ofHom (algebraMap K E))) :
    Nonempty (E ≃ₐ[K] Y.functionField) := by
  have hη : η (IsLocalRing.closedPoint E) = genericPoint Y := by
    obtain ⟨s, _, hs⟩ := Flat.generalizingMap η
      (genericPoint_specializes (η (IsLocalRing.closedPoint E)))
    exact (congrArg η (Subsingleton.elim _ s)).trans hs
  have hfac : ∃ u : Y.presheaf.stalk (η (IsLocalRing.closedPoint E)) ⟶ CommRingCat.of E,
      Spec.map u ≫ Y.fromSpecStalk (η (IsLocalRing.closedPoint E)) = η :=
    ⟨Scheme.stalkClosedPointTo η, Scheme.Spec_stalkClosedPointTo_fromSpecStalk η⟩
  rw [hη] at hfac
  obtain ⟨u, hu⟩ := hfac
  have : Mono (Spec.map u) := mono_of_mono_fac hu
  have : Surjective (Spec.map u) := ⟨Function.surjective_to_subsingleton _⟩
  have hbij := isIso_SpecMap_iff.mp (Flat.isIso_of_surjective_of_mono (Spec.map u))
  have hbase : CommRingCat.ofHom (algebraMap K Y.functionField) ≫ u =
      CommRingCat.ofHom (algebraMap K E) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Y.fromSpecStalk_genericPoint_comp_over (k := K),
      ← Category.assoc, hu, hK]
  exact ⟨(AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective u.hom hbij)
    fun c => congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of E => f c) hbase).symm⟩

/-- **The genus is `dim H¹(X, 𝒪_X)`.** For a smooth projective curve `X` with function field
`E`, Tau Ceti's first cohomology of `𝒪_X` has dimension the genus of `E`: its dual is the space
of regular Weil differentials (Stichtenoth, Remark 1.5.12). -/
theorem finrank_cohomology_one_eq_genus (hE : IsCurveFunctionField K E) (X : SmoothProjCurve K)
    (η : SAV.spec K E ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    letI : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
    Module.finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X.toOver.left).obj 1) = genus K E := by
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  have : AlgebraicGeometry.IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have := hη.1
  have := hη.2
  obtain ⟨t⟩ := exists_genericEquiv (K := K) (E := E) (Y := X.toOver.left) η.left η.w
  have : ∀ x : X.toOver.left, IsRegularLocalRing (X.toOver.left.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth X.toOver.hom
  have : X.toOver.left.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from X.toOver.hom]
    infer_instance⟩
  have : AlgebraicGeometry.IsNoetherian X.toOver.left := X.toOver.hom.noetherian_dom
  have hex : ValuativeCriterion.Existence (X.toOver.left ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed X.toOver.hom)).1
  have hdim (x : X.toOver.left) : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have : Algebra.EssFiniteType K X.toOver.left.functionField :=
    .of_surjective t.toAlgHom t.surjective
  have hF : TauCeti.IsFunctionField K X.toOver.left.functionField :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (t.trdeg_eq.symm.trans hE.trdeg_eq_one)
  have : GeometricallyIntegral (X.toOver.left ↘ Spec (.of K)) := X.geometricallyIntegral
  have hk : IsIntegrallyClosedIn K X.toOver.left.functionField :=
    isIntegrallyClosedIn_functionField_of_geometricallyIntegral
  have := finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF 0
  rw [← Scheme.Modules.finrank_cohomology_congr K (sheafZeroIsoTrivial hdim) 1,
    ← Subspace.dual_finrank_eq,
    (cohomologyOneDualEquivWeilDifferentialFiltration hex hdim hF 0).finrank_eq, map_zero,
    TauCeti.finrank_weilDifferentialFiltration_zero hF hk, genus_eq_tauCeti_of_algEquiv t]

/-- openai/math's `h¹(𝒪)` of a curve does not change under extension of the base field. -/
theorem h_sftBaseChange (X : SmoothProjCurve K) (K' : Type) [Field K'] [Algebra K K'] :
    (X.sftBaseChange K').X.𝒪.self.h (X.sftBaseChange K').π 1 =
      X.toSFT.X.𝒪.self.h X.toSFT.π 1 := by
  have : CompactSpace X.toSFT.X :=
    (quasiCompact_iff_compactSpace X.toOver.hom).mp inferInstance
  have : QuasiSeparatedSpace X.toSFT.X := quasiSeparatedSpace_of_quasiSeparated X.toOver.hom
  exact (X.toSFT.cart _).hom.map𝒪.isBC_toMod.h_eq (X.toSFT.cart _).pb
    X.toSFT.X.𝒪.vb_self.qc 1

/-- **The Jacobian of a curve has dimension the genus.** -/
theorem dimNat_eq_genus [CharZero K] (hE : IsCurveFunctionField K E) (X : SmoothProjCurve K)
    (η : SAV.spec K E ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) (𝒥 : X.AbelJacobiSystem) :
    (ofTC 𝒥.J).dimNat = genus K E := by
  obtain ⟨K', _, _, y, J₀, a, ha, hdim⟩ := exists_albanese_krullDim_eq X
  have h := AbelianVariety.dim_eq_of_iso ((𝒥.isAlbanese K' y).uniqueUpToIso ha)
  have h₁ := AV.baseChange_dim (k := K') (ofTC 𝒥.J)
  have h₂ := AV.baseChange_dim (k := K') (ofTC J₀)
  have hJ : (ofTC 𝒥.J).dim = topologicalKrullDim J₀.toOver.left := by
    rw [← h₁]
    exact h.trans h₂
  have hg := finrank_cohomology_one_eq_genus hE X η hη
  rw [← h_eq_finrank_cohomology] at hg
  unfold SAV.AbVar.dimNat
  rw [hJ, hdim, h_sftBaseChange X K']
  simpa using hg

end Curve

end SectionConjecture.JacobianGenus
