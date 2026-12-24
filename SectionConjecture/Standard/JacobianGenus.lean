import OAI.NumberTheory.Transcendence.ToposInterop.SheafCohomology
import OAI.NumberTheory.Transcendence.TopSite.Coverage
import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# The dimension of the Jacobian is the genus

The Lie algebra of `Pic⁰` of a curve is `H¹(X, 𝒪_X)` in openai/math's cohomology
(`PicCore.Tangent`), while Tau Ceti identifies `dim H¹(X, 𝒪_X)`, in Mathlib's sheaf cohomology,
with the genus of the function field
(`SchemeWeilDivisor.finrank_cohomology_one_sheaf_zero_eq_genus`).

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

end SectionConjecture.JacobianGenus
