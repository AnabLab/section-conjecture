import SectionConjecture.AbelianVarieties.Cyclic
import SectionConjecture.Phase2.HighProjection.Differential
import OAI.AlgebraicGeometry.FunctionFieldBSD.LieAlgebras.DualAssembly

/-!
# Evaluation along a translated tangent vector

The translated differentials of regular functions give the rank tests used in the proof of
`lem:ax-product` in §3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.AV.Chart

open AlgebraicGeometry CategoryTheory SAV Phase2 DualNumber
open scoped DualNumber MonObj

variable {A : AbVar ℂ}

private abbrev dualIncl (R : Type) [CommRing R] [Algebra ℂ R] : R →ₐ[ℂ] R[ε] :=
  (Algebra.ofId R R[ε]).restrictScalars ℂ

private abbrev dualRed (R : Type) [CommRing R] [Algebra ℂ R] : R[ε] →ₐ[ℂ] R :=
  TrivSqZeroExt.fstHom ℂ R R

private def dualCoeff {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R →ₐ[ℂ] S) : R[ε] →ₐ[ℂ] S[ε] where
  __ := DualNumber.mapCoeff e.toRingHom
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ R R[ε], IsScalarTower.algebraMap_apply ℂ S S[ε]]
    exact (DFunLike.congr_fun (DualNumber.mapCoeff_comp_algebraMap e.toRingHom) _).trans
      (congrArg (algebraMap S S[ε]) (e.commutes c))

private def dualPoint (v : LieC A) : spec ℂ ℂ[ε] ⟶ A.sch :=
  Over.homMk v.dualPt.hom (by
    have e := congrArg Scheme.pt.hom v.pt_dualPt
    change v.dualPt.hom ≫ A.sch.hom =
      Sp.map (algebraMap ℂ ℂ[ε]) ≫ ((Additive.toMul (0 : A.Point ℂ)).left ≫ A.sch.hom) at e
    rw [Over.w, spec_self] at e
    exact e.trans (Category.comp_id _))

private theorem dualPoint_red (v : LieC A) :
    specMap (dualRed ℂ) ≫ dualPoint v = (1 : spec ℂ ℂ ⟶ A.sch) := by
  ext1
  exact congrArg Scheme.pt.hom v.map_red_dualPt

private theorem dualPoint_base (v : LieC A) :
    dualPoint v ≫ base A = specMap (dualIncl ℂ) := by
  ext1
  exact Over.w (dualPoint v)

private def dualChart (C : Chart A) (v : LieC A) : spec ℂ C.R[ε] ⟶ A.sch :=
  (specMap (dualIncl C.R) ≫ C.inclusion) *
    (specMap (dualCoeff (Algebra.ofId ℂ C.R)) ≫ dualPoint v)

private theorem dualChart_red (C : Chart A) (v : LieC A) :
    specMap (dualRed C.R) ≫ dualChart C v = C.inclusion := by
  have h₁ : specMap (dualRed C.R) ≫ specMap (dualIncl C.R) = 𝟙 _ := by
    rw [← specMap_comp, ← specMap_id]
    rfl
  have h₂ : specMap (dualRed C.R) ≫ specMap (dualCoeff (Algebra.ofId ℂ C.R)) =
      specMap (Algebra.ofId ℂ C.R) ≫ specMap (dualRed ℂ) := by
    rw [← specMap_comp, ← specMap_comp]
    rfl
  simp only [dualChart, MonObj.comp_mul, ← Category.assoc, h₁, h₂, Category.id_comp]
  rw [Category.assoc, dualPoint_red, MonObj.comp_one, mul_one]

private theorem dualChart_at (C : Chart A) (v : LieC A) (e : C.R →ₐ[ℂ] ℂ) :
    specMap (dualCoeff e) ≫ dualChart C v = dualPoint v ≫ shift (- C.point e) := by
  have h₁ : specMap (dualCoeff e) ≫ specMap (dualIncl C.R) =
      specMap (dualIncl ℂ) ≫ specMap e := by
    rw [← specMap_comp, ← specMap_comp]
    congr 1
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (DualNumber.mapCoeff_comp_algebraMap e.toRingHom) x
  have h₂ : specMap (dualCoeff e) ≫ specMap (dualCoeff (Algebra.ofId ℂ C.R)) = 𝟙 _ := by
    rw [← specMap_comp, ← specMap_id]
    congr 1
    apply AlgHom.ext
    intro x
    apply TrivSqZeroExt.ext <;> exact e.commutes _
  calc
    _ = (specMap (dualIncl ℂ) ≫ Additive.toMul (C.point e)) * dualPoint v := by
      simp only [dualChart, MonObj.comp_mul, ← Category.assoc, h₁, h₂, Category.id_comp, point]
      rw [Category.assoc]
      rfl
    _ = _ := by
      rw [shift, GrpObj.comp_div, Category.comp_id, ← Category.assoc, dualPoint_base]
      change _ = _ / (specMap (dualIncl ℂ) ≫ (Additive.toMul (C.point e))⁻¹)
      rw [GrpObj.comp_inv, div_inv_eq_mul, mul_comm]

private theorem eval_snd_stalk {R : Type} [CommRing R] (e : R →+* ℂ) (s : (Sp R[ε]).Raw) :
    (Sp.pt e).eval (fun q ↦ ((Sp.dualOs q).eval s).snd) =
      ((Sp.pt (DualNumber.mapCoeff e)).eval s).snd := by
  let p := (Sp.pt e).support
  let δ := (Sp.pt e).evalOs
  have he : δ.comp (Sp.stalkPt p) = e := by
    have h := congrArg Scheme.pt.toRingHom (Scheme.pt.ptOs_map_evalOs (Sp.pt e))
    rwa [Sp.toRingHom_map, Sp.toRingHom_pt] at h
  have : IsLocalHom (DualNumber.mapCoeff δ) := by
    constructor
    intro a h
    apply isUnit_of_map_unit (DualNumber.red _)
    exact isUnit_of_map_unit δ _ (h.map (DualNumber.red _))
  have hd : (Sp.dualOs p).map (DualNumber.mapCoeff δ) = Sp.pt (DualNumber.mapCoeff e) := by
    rw [Sp.dualOs, Sp.pt_map]
    congr 1
    apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext <;> exact DFunLike.congr_fun he _
  rw [← hd, Scheme.pt.eval_map, DualNumber.snd_mapCoeff]
  rfl

/-- On an affine chart, the derivative of a raw function along the translate of a fixed tangent
vector is represented by a raw function that is regular wherever the original function is
regular. -/
theorem exists_regAt_translated_raw (C : Chart A) (f : C.R →ₐ[ℂ] ℂ) (v : LieC A)
    (t : A.sch.left.Raw) (ht : A.sch.left.RegAt (image (C.point f)) t) :
    ∃ b : (Sp C.R).Raw, (Sp C.R).RegAt (Sp.pt f.toRingHom).support b ∧
      ∀ e : C.R →ₐ[ℂ] ℂ, (Sp.pt e.toRingHom).eval b =
        v.raw ((shift (-(C.point e))).left.rawMap t) := by
  let p := (Sp.pt f.toRingHom).support
  let m := (dualChart C v).left
  let b : (Sp C.R).Raw := fun q ↦ ((Sp.dualOs q).eval (m.rawMap t)).snd
  refine ⟨b, ?_, ?_⟩
  · apply Sp.regAt_snd
    apply Scheme.RegAt.map
    have hred : Sp.map (DualNumber.red C.R) ≫ m = C.inclusion.left :=
      congrArg Over.Hom.left (dualChart_red C v)
    have hp : m (Sp.map (DualNumber.red C.R) p) = image (C.point f) :=
      (congrArg (fun h : Sp C.R ⟶ A.sch.left ↦ h p) hred).trans rfl
    rwa [hp]
  · intro e
    change (Sp.pt e.toRingHom).eval (fun q ↦ ((Sp.dualOs q).eval (m.rawMap t)).snd) = _
    rw [eval_snd_stalk, ← Scheme.pt.eval_pt]
    have hpt : m.pt (Sp.pt (DualNumber.mapCoeff e.toRingHom)) =
        (shift (-(C.point e))).left.pt v.dualPt :=
      Scheme.pt.ext (congrArg Over.Hom.left (dualChart_at C v e))
    rw [hpt, Scheme.pt.eval_pt, Scheme.Hom.Tangent.eval_dualPt]
    rfl

end SectionConjecture.AV.Chart
