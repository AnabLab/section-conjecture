module
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
public import OAI.NumberTheory.Transcendence.ToposInterop.SheafCohomology
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologyBridge

/-!
# Bridge between `ModSh.H` and sheaf cohomology over a field

For a scheme `X` over a field `k`, openai/math defines cohomology of a module `M` over the
structure sheaf (`ModSh`, in the Godement model) as `ModSh.H M i` with dimension `ModSh.h M f i`
([`Euler.lean`](https://github.com/openai/math)). Separately, Mathlib and Stacks formalizations
compute sheaf cohomology of `F : X.Modules` from injective resolutions: as the abelian group
`Hgroup X.ringCatSheaf ⊤ n F`, as `Sheaf.H` of the underlying sheaf of abelian groups, and as
the `k`-vector space `AlgebraicGeometry.cohomologyOverField k f F n` (Stacks Project, Tag 01F1).

Before this file, the pieces `M.toAbSh.toSheafH` (between `ModSh.H` and `Sheaf.H`),
`schemeHgroupTopAddEquivSheafH` (between `Hgroup` and `Sheaf.H`) and
`AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup` (between `cohomologyOverField` and
`Hgroup`) existed separately, but there was no equivalence — additive, `k`-linear or on
`finrank` — between `ModSh.H` / `ModSh.h` and `cohomologyOverField`. We searched Mathlib,
openai/math, Stacks, TauCeti and this repository for such a comparison and did not find one.

## Main results

* `SectionConjecture.ModShBridge.hAddEquivCohomologyOverField`: additive equivalence
  `ModSh.H M (n : ℤ) ≃+ cohomologyOverField k f (X.modFunctor.obj M) n`.
* `SectionConjecture.ModShBridge.hLinearEquivCohomologyOverField`: `k`-linear equivalence
  `ModSh.H M (n : ℤ) ≃ₗ[k] cohomologyOverField k f (X.modFunctor.obj M) n`, where the scalar
  action on the left comes from `M.scalar f.spSections`.
* `SectionConjecture.ModShBridge.h_eq_finrank_cohomologyOverField`: equality of dimensions
  `ModSh.h M f (n : ℤ) = Module.finrank k (cohomologyOverField k f (X.modFunctor.obj M) n)`.

Along the way we prove that global scalar multiplication by `r : Γ(X, ⊤)` on a sheaf of
modules, transported to the derived global sections functor, acts on
`cohomologyOverField` by multiplication by the corresponding element of `k`
(`rightDerived_map_smulGlobal` and `cohomologyOverFieldMap_smulGlobal`).
-/

public section
noncomputable section
open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Opposite TopologicalSpace
open scoped RingSh.Realization ToposInterop

namespace SectionConjecture.ModShBridge

variable {X : Scheme.{0}}

/-- Restriction of a global section `r : Γ(X, ⊤)` to an open `U ⊆ X`, valued in the
underlying module of the sheaf of rings. -/
abbrev restrictGlobalS (U : X.Opens) (r : Γ(X, ⊤)) : X.ringCatSheaf.obj.obj (.op U) :=
  X.presheaf.map (homOfLE le_top).op r

/-- Multiplication by a global section `r : Γ(X, ⊤)` on a sheaf of modules `M : X.Modules`,
as an endomorphism in the category of sheaves of `𝒪_X`-modules. -/
@[expose] def smulGlobal (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M where
  val.app U := by
    let : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    exact ModuleCat.ofHom <|
      LinearMap.lsmul (X.ringCatSheaf.obj.obj U) (M.val.obj U) (restrictGlobalS U.unop r)
  val.naturality {U V} f := by
    let : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    let : CommRing (X.ringCatSheaf.obj.obj V) :=
      inferInstanceAs (CommRing (X.presheaf.obj V))
    ext x
    dsimp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.lsmul_apply]
    rw [M.val.map_smul]
    change restrictGlobalS V.unop r • M.val.map f x =
      X.ringCatSheaf.obj.map f (restrictGlobalS U.unop r) • M.val.map f x
    congr 1
    change X.presheaf.map (homOfLE le_top).op r =
      X.presheaf.map f (X.presheaf.map (homOfLE le_top).op r)
    rw [← Functor.map_comp_apply]
    congr

/-- Scalar multiplication on `ModSh` transported to `X.Modules` agrees with `smulGlobal`. -/
lemma smulEnd_eq_smulGlobal (M : ModSh.{0,0,0} X.𝒪) (r : X.𝒪.Sections) :
    X.modFunctor.map (M.smulEnd r) =
      smulGlobal (X.modFunctor.obj M) (X.fromSec ⊤ (X.𝒪.toSec ⊤ r)) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  apply (X.modSec M U).injective
  rw [Scheme.modSec_map]
  have hsmul : (smulGlobal (X.modFunctor.obj M) (X.fromSec ⊤ (X.𝒪.toSec ⊤ r))).app U x =
      X.presheaf.map U.leTop.op (X.fromSec ⊤ (X.𝒪.toSec ⊤ r)) • x := rfl
  rw [hsmul, X.modSec_smul, X.secEquiv_res]
  have h1 : X.secEquiv ⊤ (X.fromSec ⊤ (X.𝒪.toSec ⊤ r)) = X.𝒪.toSec ⊤ r :=
    (X.secEquiv ⊤).apply_symm_apply _
  rw [h1]
  apply Sheets.Hom.ext
  funext p
  funext hx
  simp only [ModSh.Hom.sec_apply, ModSh.smulEnd_apply]
  rfl

/-- Scalar multiplication by `s` on a module object in `ModuleCat`. -/
abbrev smulMod {R0 : Type*} [CommRing R0] (J : ModuleCat.{0} R0) (s : R0) : J ⟶ J :=
  ModuleCat.ofHom (LinearMap.lsmul R0 J s)

/-- Restricting a global section from `⊤` to `⊤` is the identity. -/
lemma restrictGlobalS_top (X : Scheme.{0}) (s : Γ(X, ⊤)) :
    restrictGlobalS (⊤ : X.Opens) s = s := by
  change X.presheaf.map (homOfLE le_top).op s = s
  have h1 : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  rw [h1, Functor.map_id_apply]

/-- Multiplication by a global section commutes with morphisms of sheaves of modules. -/
lemma smulGlobal_naturality {J K : X.Modules} (u : J ⟶ K) (s : Γ(X, ⊤)) :
    u ≫ smulGlobal K s = smulGlobal J s ≫ u := by
  apply Scheme.Modules.hom_ext
  intro U
  ext y
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  simp only [AddCommGrpCat.comp_apply]
  have hsg (M : X.Modules) (z : M.val.obj (op U)) :
      (smulGlobal M s).val.app (op U) z = restrictGlobalS U s • z := rfl
  change (smulGlobal K s).val.app (op U) (u.val.app (op U) y) =
    u.val.app (op U) ((smulGlobal J s).val.app (op U) y)
  rw [hsg J y, hsg K (u.val.app (op U) y)]
  exact ((u.val.app (op U)).hom.map_smul _ y).symm

local notation "modΓ" => SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))

/-- Applying global sections to `smulGlobal` gives scalar multiplication on sections. -/
lemma modΓ_map_smulGlobal (J : X.Modules) (s : Γ(X, ⊤)) :
    (modΓ).map (smulGlobal J s) = smulMod (R0 := Γ(X, ⊤)) ((modΓ).obj J) s := by
  let _ : CommRing (X.ringCatSheaf.obj.obj (op ⊤)) :=
    inferInstanceAs (CommRing (X.presheaf.obj (op ⊤)))
  apply ModuleCat.hom_ext
  have hL : ((modΓ).map (smulGlobal J s)).hom =
      LinearMap.lsmul (X.ringCatSheaf.obj.obj (op ⊤)) ((modΓ).obj J) (restrictGlobalS ⊤ s) := rfl
  rw [hL, restrictGlobalS_top]
  rfl

/-- Naturality of scalar multiplication on `ModuleCat` morphisms. -/
lemma smulMod_naturality {S : Type} [CommRing S] {V W : ModuleCat.{0} S} (f : V ⟶ W) (s : S) :
    f ≫ smulMod W s = smulMod V s ≫ f := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun x => (f.hom.map_smul s x).symm)

/-- Scalar multiplication conjugated across an isomorphism of `R`-modules. -/
lemma iso_conj_smulMod {S : Type} [CommRing S] {V W : ModuleCat.{0} S} (e : V ≅ W) (s : S) :
    e.hom ≫ smulMod W s ≫ e.inv = smulMod V s := by
  rw [← Category.assoc, smulMod_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The homology map of a scalar-multiple-of-identity chain map is scalar multiplication
on homology. -/
lemma homologyMap_smul_complex {S : Type*} [CommRing S] {n : ℕ}
    (K : HomologicalComplex (ModuleCat.{0} S) (ComplexShape.up ℕ))
    (φ : K ⟶ K) (s : S) (hφ : φ = s • 𝟙 K) :
    HomologicalComplex.homologyMap φ n = smulMod (K.homology n) s := by
  subst hφ
  have h1 : HomologicalComplex.homologyMap (s • 𝟙 K) n =
      s • HomologicalComplex.homologyMap (𝟙 K) n := by
    unfold HomologicalComplex.homologyMap
    have hmap : (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} S)
        (ComplexShape.up ℕ) n).map (s • 𝟙 K) =
        s • (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} S)
          (ComplexShape.up ℕ) n).map (𝟙 K) := by
      ext <;> rfl
    rw [hmap, ShortComplex.homologyMap_smul]
    rfl
  rw [h1, HomologicalComplex.homologyMap_id]
  exact (ModuleCat.lsmul_eq_smul_id _ _).symm

/-- Right derived global sections map `smulGlobal s` to multiplication by `s`. -/
lemma rightDerived_map_smulGlobal (F : X.Modules) (s : Γ(X, ⊤)) (n : ℕ) :
    ((modΓ).rightDerived n).map (smulGlobal F s) =
      smulMod (R0 := Γ(X, ⊤)) (((modΓ).rightDerived n).obj F) s := by
  let _ : CommRing (X.ringCatSheaf.obj.obj (op ⊤)) :=
    inferInstanceAs (CommRing (X.presheaf.obj (op ⊤)))
  have hAdd : (modΓ).Additive := by
    dsimp [SheafOfModules.evaluation]
    infer_instance
  let P : InjectiveResolution F := Classical.choice (HasInjectiveResolution.out (Z := F))
  let g : P.cocomplex ⟶ P.cocomplex :=
    { f := fun q => smulGlobal (P.cocomplex.X q) s
      comm' := by
        intro i j h
        exact (smulGlobal_naturality (P.cocomplex.d i j) s).symm }
  let K := ((modΓ).mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  have hgmap := homologyMap_smul_complex (S := Γ(X, ⊤)) (n := n) K
    (((modΓ).mapHomologicalComplex (ComplexShape.up ℕ)).map g) s
    (by
      apply HomologicalComplex.hom_ext
      intro q
      change (modΓ).map (smulGlobal (P.cocomplex.X q) s) = _
      rw [modΓ_map_smulGlobal]
      exact ModuleCat.lsmul_eq_smul_id _ _)
  have w : P.ι ≫ g = (CochainComplex.single₀ X.Modules).map (smulGlobal F s) ≫ P.ι := by
    apply HomologicalComplex.hom_ext
    intro q
    simp only [HomologicalComplex.comp_f]
    by_cases hq : q = 0
    · subst hq
      rw [CochainComplex.single₀_map_f_zero]
      exact smulGlobal_naturality (P.ι.f 0) s
    · apply (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 F q hq).eq_of_src
  rw [Functor.rightDerived_map_eq (modΓ) n _ g w]
  erw [show ((modΓ).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{0} Γ(X, ⊤)) (ComplexShape.up ℕ) n).map g =
      HomologicalComplex.homologyMap _ n from rfl, hgmap]
  exact iso_conj_smulMod (@InjectiveResolution.isoRightDerivedObj _ _ _ _ _ _ _ _ P (modΓ) hAdd n) s

/-- The ring homomorphism `k → Γ(X, ⊤)` used to restrict scalars on `cohomologyOverField`
sends `a : k` to `f.appLE ⊤ ⊤ le_top (Sp.global a)`. -/
lemma rho_eq_appLE (k : Type) [Field k] (f : X ⟶ Spec (.of k)) (a : k) :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom a =
      f.appLE ⊤ ⊤ le_top (Sp.global a) := by
  have h1 : ((Scheme.ΓSpecIso (.of k)).inv).hom a = Sp.global a := rfl
  exact congrArg (fun g => (f.appLE ⊤ ⊤ le_top).hom g) h1

/-- On `cohomologyOverField`, the induced map of global scalar multiplication by
`f.appLE ⊤ ⊤ le_top (Sp.global a)` is multiplication by `a : k`. -/
lemma cohomologyOverFieldMap_smulGlobal (k : Type) [Field k] (f : X ⟶ Spec (.of k))
    (F : X.Modules) (a : k) (n : ℕ) (x : ↑(cohomologyOverField k f F n)) :
    cohomologyOverFieldMap k f (smulGlobal F (f.appLE ⊤ ⊤ le_top (Sp.global a))) n x =
      a • x := by
  unfold cohomologyOverFieldMap
  erw [ModuleCat.restrictScalars.map_apply]
  erw [rightDerived_map_smulGlobal]
  rw [← rho_eq_appLE k f a]
  rfl

/-- Natural isomorphism between right derived global sections of the underlying abelian
sheaf and `Sheaf.functorH` at the terminal object, used for naturality of the comparison. -/
def hgroupTopNatIso (X : Scheme.{0}) (n : ℕ) :
    (SheafOfModules.toSheaf X.ringCatSheaf ⋙
      (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat).obj (op ⊤)).rightDerived n ≅
    SheafOfModules.toSheaf X.ringCatSheaf ⋙ Sheaf.functorH (Opens.grothendieckTopology X) n :=
  ModuleSheafCohomology.sectionsComparisonIso
      (Opens.grothendieckTopology X) X.ringCatSheaf (⊤ : X.Opens) n ≪≫
    (Functor.isoWhiskerLeft (SheafOfModules.toSheaf X.ringCatSheaf)
      (Stacks.Cohomology.SiteSections.nonempty_extFunctorObj_iso_rightDerived_sheafSections
        (Opens.grothendieckTopology X) (⊤ : X.Opens) n).some).symm ≪≫
    Functor.isoWhiskerLeft (SheafOfModules.toSheaf X.ringCatSheaf)
      (Stacks.Cohomology.TerminalCohomology.functorHIso
        (Opens.grothendieckTopology X) (⊤ : X.Opens)
        Stacks.Cohomology.TerminalCohomology.topIsTerminal n)

/-- Additive equivalence between openai/math's `ModSh.H` in degree `(n : ℤ)` and the
field-module sheaf cohomology `cohomologyOverField` in degree `n`. It is the composite of
`M.toAbSh.toSheafH`, `(schemeHgroupTopAddEquivSheafH ...).symm` and
`(cohomologyOverFieldAddEquivHgroup ...).symm`. -/
@[expose] def hAddEquivCohomologyOverField (k : Type) [Field k] (f : X ⟶ Spec (.of k))
    (M : ModSh.{0,0,0} X.𝒪) (n : ℕ) :
    ↑(ModSh.H M (n : ℤ)) ≃+ ↑(cohomologyOverField k f (X.modFunctor.obj M) n) :=
  (M.toAbSh.toSheafH (TopSite.topology_eq X) n).trans
    ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n
      (X.modFunctor.obj M)).symm.trans
      (AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup k f (X.modFunctor.obj M) n).symm)

/-- Transporting `smulEnd` on `ModSh` through `modFunctor` and `toSheaf` matches
`smulGlobal` on the underlying sheaf of modules. -/
lemma sheaf_map_smulEnd_eq (k : Type) [Field k] (f : X ⟶ Spec (.of k)) (M : ModSh.{0,0,0} X.𝒪)
    (a : k) :
    ((TopSite X).abFunctor (TopSite.topology_eq X)).map (M.smulEnd (f.spSections a)).toAbSh =
      (SheafOfModules.toSheaf X.ringCatSheaf).map
        (smulGlobal (X.modFunctor.obj M) (f.appLE ⊤ ⊤ le_top (Sp.global a))) := by
  have h1 : X.fromSec ⊤ (X.𝒪.toSec ⊤ (f.spSections a)) =
      f.appLE ⊤ ⊤ le_top (Sp.global a) := by
    have hh : X.𝒪.toSec ⊤ (f.spSections a) = f.spSec ⊤ a := rfl
    rw [hh, f.spSec_eq]
    exact (X.secEquiv ⊤).symm_apply_apply _
  rw [← h1, ← smulEnd_eq_smulGlobal]
  rfl

/-- Naturality of `schemeHgroupTopAddEquivSheafH` for endomorphisms of `F`. -/
lemma h2_map_naturality (X : Scheme.{0}) (n : ℕ) (F : X.Modules) (g : F ⟶ F)
    (z : ↑(Hgroup X.ringCatSheaf ⊤ n F)) :
    ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n F)
      ((Hfunctor X.ringCatSheaf ⊤ n).map g z)) =
    Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map g) n
      ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n F) z) := by
  exact NatTrans.naturality_apply ((hgroupTopNatIso X n).hom) g z

/-- Compatibility of `M.toAbSh.toSheafH` with multiplication by `f.spSections a`. -/
lemma h1_smulEnd (k : Type) [Field k] (f : X ⟶ Spec (.of k)) (M : ModSh.{0,0,0} X.𝒪) (a : k)
    (n : ℕ) (x : ↑(ModSh.H M (n : ℤ))) :
    (M.toAbSh.toSheafH (TopSite.topology_eq X) n) (((M.smulEnd (f.spSections a)).H (n : ℤ)) x) =
      Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map
        (smulGlobal (X.modFunctor.obj M) (f.appLE ⊤ ⊤ le_top (Sp.global a)))) n
        ((M.toAbSh.toSheafH (TopSite.topology_eq X) n) x) := by
  have hnat := AbSh.toSheafH_naturality (M.smulEnd (f.spSections a)).toAbSh
    (TopSite.topology_eq X) n x
  rw [← sheaf_map_smulEnd_eq k f M a]
  exact hnat

set_option maxHeartbeats 400000 in
/-- `k`-linear equivalence between `ModSh.H M (n : ℤ)` and `cohomologyOverField` in degree `n`,
where `ModSh.H M (n : ℤ)` carries the `k`-module structure `M.scalar f.spSections`. -/
def hLinearEquivCohomologyOverField (k : Type) [Field k] (f : X ⟶ Spec (.of k))
    (M : ModSh.{0,0,0} X.𝒪) (n : ℕ) :
    letI := M.scalar f.spSections
    ↑(ModSh.H M (n : ℤ)) ≃ₗ[k] ↑(cohomologyOverField k f (X.modFunctor.obj M) n) := by
  let _ := M.scalar f.spSections
  refine { hAddEquivCohomologyOverField k f M n with map_smul' := fun a x => ?_ }
  change hAddEquivCohomologyOverField k f M n (a • x) =
    a • hAddEquivCohomologyOverField k f M n x
  rw [← M.smulEnd_H f.spSections a (n : ℤ) x]
  change (AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup k f
      (X.modFunctor.obj M) n).symm
      ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n
        (X.modFunctor.obj M)).symm
        ((M.toAbSh.toSheafH (TopSite.topology_eq X) n)
          (((M.smulEnd (f.spSections a)).H (n : ℤ)) x))) =
    a • hAddEquivCohomologyOverField k f M n x
  rw [h1_smulEnd k f M a n x]
  have hy : Sheaf.H.map ((SheafOfModules.toSheaf X.ringCatSheaf).map
        (smulGlobal (X.modFunctor.obj M) (f.appLE ⊤ ⊤ le_top (Sp.global a)))) n
        ((M.toAbSh.toSheafH (TopSite.topology_eq X) n) x) =
      (Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n
        (X.modFunctor.obj M))
        ((Hfunctor X.ringCatSheaf ⊤ n).map
          (smulGlobal (X.modFunctor.obj M) (f.appLE ⊤ ⊤ le_top (Sp.global a)))
          ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n
            (X.modFunctor.obj M)).symm
            ((M.toAbSh.toSheafH (TopSite.topology_eq X) n) x))) := by
    erw [h2_map_naturality, AddEquiv.apply_symm_apply]
  erw [hy, AddEquiv.symm_apply_apply]
  have hn := congrArg
    (AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup k f (X.modFunctor.obj M) n).symm
    (AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup_naturality k f
      (smulGlobal (X.modFunctor.obj M) (f.appLE ⊤ ⊤ le_top (Sp.global a))) n
      ((AlgebraicGeometry.cohomologyOverFieldAddEquivHgroup k f (X.modFunctor.obj M) n).symm
        ((Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X n
          (X.modFunctor.obj M)).symm
          ((M.toAbSh.toSheafH (TopSite.topology_eq X) n) x))))
  simp only [AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply] at hn
  erw [← hn]
  exact cohomologyOverFieldMap_smulGlobal k f (X.modFunctor.obj M) a n _

/-- The Euler-characteristic dimension `ModSh.h M f (n : ℤ)` equals the finite rank of
`cohomologyOverField` in degree `n`. -/
theorem h_eq_finrank_cohomologyOverField (k : Type) [Field k] (f : X ⟶ Spec (.of k))
    (M : ModSh.{0,0,0} X.𝒪) (n : ℕ) :
    ModSh.h M f (n : ℤ) =
      Module.finrank k (cohomologyOverField k f (X.modFunctor.obj M) n) := by
  let _ := M.scalar f.spSections
  exact (hLinearEquivCohomologyOverField k f M n).finrank_eq

end SectionConjecture.ModShBridge
