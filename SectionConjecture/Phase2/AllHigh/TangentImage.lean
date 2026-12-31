import SectionConjecture.Phase2.AllHigh.EndDerivative
import SectionConjecture.Phase2.AllHigh.TangentSpace
import OAI.AlgebraicGeometry.Stratification.Basic
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point

/-! # Tangents of reduced closed subschemes -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.Phase2.AllHigh

open AlgebraicGeometry CategoryTheory SAV Filter TopologicalSpace AV
open OAI.AlgebraicGeometry.Stratification.Basic
open scoped Topology MonObj

private theorem eval_dualPt_eq_bot_iff {X S : Scheme} (f : X ⟶ S)
    (I : X.IdealSheafData) {x : X.pt ℂ} (v : f.Tangent x) (hbase : I.eval x = ⊥) :
    I.eval v.dualPt = ⊥ ↔ ∀ b ∈ I.stalk x.support, v b = 0 := by
  have hx : I.stalk x.support ≤ RingHom.ker x.evalOs :=
    by rwa [I.eval_eq x, Ideal.map_eq_bot_iff_le_ker] at hbase
  have hd : v.dualPt.evalOs' x.support v.support_dualPt = v.dualHom :=
    Scheme.pt.evalOs'_ptOs_map x.support v.dualHom v.support_dualPt
  rw [I.eval_eq' _ _ v.support_dualPt, hd, Ideal.map_eq_bot_iff_le_ker]
  constructor
  · intro h b hb
    exact congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (h hb))
  · intro h b hb
    apply RingHom.mem_ker.mpr
    change (⟨x.evalOs b, v b⟩ : DualNumber ℂ) = 0
    rw [RingHom.mem_ker.mp (hx hb), h b hb]
    rfl

private theorem kills_localEquations_iff_eval_dualPt {X S : Scheme} (f : X ⟶ S)
    (D : Closeds X) {x : X.pt ℂ} (v : f.Tangent x)
    (hbase : (Scheme.IdealSheafData.vanishingIdeal D).eval x = ⊥) :
    (∀ s : X.Raw, LocalEquation X (D : Set X) x.support s → v.raw s = 0) ↔
      (Scheme.IdealSheafData.vanishingIdeal D).eval v.dualPt = ⊥ := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  have hl (s : X.Raw) : LocalEquation X (D : Set X) x.support s ↔
      X.RegAt x.support s ∧ s x.support ∈ I.stalk x.support :=
    localEquation_iff (X := X) D x.support s
  change (∀ s : X.Raw, LocalEquation X (D : Set X) x.support s → v.raw s = 0) ↔
    I.eval v.dualPt = ⊥
  rw [eval_dualPt_eq_bot_iff f I v hbase]
  constructor
  · intro h b hb
    obtain ⟨s, hs, hval⟩ := X.exists_regAt b
    have hmem : s x.support ∈ I.stalk x.support := hval.symm ▸ hb
    have hzero := h s ((hl s).mpr ⟨hs, hmem⟩)
    change v (s x.support) = 0 at hzero
    rwa [hval] at hzero
  · intro h s hs
    exact h (s x.support) ((hl s).mp hs).2

private theorem exists_tangent_lift_iff_eval {X S : Scheme} (f : X ⟶ S)
    (I : X.IdealSheafData) (a : I.subscheme.pt ℂ) (v : f.Tangent (I.subschemeι.pt a)) :
    I.eval v.dualPt = ⊥ ↔ ∃ u : (I.subschemeι ≫ f).Tangent a,
      I.subschemeι.relD rfl rfl u = v := by
  let i := I.subschemeι
  rw [I.eval_eq_bot_iff_exists]
  constructor
  · rintro ⟨b, hb⟩
    have hred : b.map (DualNumber.red ℂ) = a := i.pt_injective (by
      rw [Scheme.pt.pt_map, hb, v.map_red_dualPt])
    have hbase : (i ≫ f).pt b = ((i ≫ f).pt a).map (algebraMap ℂ (DualNumber ℂ)) := by
      rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, hb, v.pt_dualPt]
    obtain ⟨u, hu⟩ := Scheme.Hom.Tangent.exists_dualPt b hred hbase
    exact ⟨u, Scheme.Hom.Tangent.dualPt_injective (by
      rw [Scheme.Hom.relD_dualPt, hu, hb])⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.dualPt, (Scheme.Hom.relD_dualPt i rfl rfl u).symm⟩

private theorem exists_tangent_lift_iff {A : AbVar ℂ} (D : Closeds A.sch.left)
    (a : (reducedClosedSubscheme D).pt ℂ)
    (v : A.sch.hom.Tangent ((reducedClosedSubschemeι D).pt a)) :
    (∀ s : A.sch.left.Raw, LocalEquation A.sch.left (D : Set A.sch.left)
        ((reducedClosedSubschemeι D).pt a).support s → v.raw s = 0) ↔
      ∃ u : (reducedClosedStructureMap A.sch.hom D).Tangent a,
        (reducedClosedSubschemeι D).relD rfl rfl u = v := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  have hbase : I.eval (I.subschemeι.pt a) = ⊥ :=
    (I.eval_eq_bot_iff_exists _).mpr ⟨a, rfl⟩
  exact (kills_localEquations_iff_eval_dualPt A.sch.hom D v hbase).trans
    (exists_tangent_lift_iff_eval A.sch.hom I a v)

private theorem shift_pt {A : AbVar ℂ} (z w : A.Point ℂ) :
    (shift z).left.pt (schemePt w) = schemePt (w - z) := by
  exact Scheme.pt.ext (congrArg Over.Hom.left (point_comp_shift z w))

/-- The tangent of the reduced subscheme on a closed set identifies with the translated
subspace used in the proof of `lem:ax-product`. The pointwise formula is the differential of
the inclusion followed by translation. -/
theorem exists_tangentSpaceAt_equiv_reduced {A : AbVar ℂ} (D : Closeds A.sch.left)
    (z : A.Point ℂ) (a : (reducedClosedSubscheme D).pt ℂ)
    (ha : (reducedClosedSubschemeι D).pt a = schemePt z) :
    ∃ e : (reducedClosedStructureMap A.sch.hom D).Tangent a ≃ₗ[ℂ]
        tangentSpaceAt (D : Set A.sch.left) z,
      ∀ v s, (e v).val.raw s = v.raw ((reducedClosedSubschemeι D ≫ (shift z).left).rawMap s) := by
  let i := reducedClosedSubschemeι D
  let X := A.sch.left
  let w := schemePt (0 : A.Point ℂ)
  let x := i.pt a
  let V := (reducedClosedStructureMap A.sch.hom D).Tangent a
  have hi : (i ≫ (shift z).left) ≫ A.sch.hom = reducedClosedStructureMap A.sch.hom D := by
    rw [Category.assoc, Over.w]
    rfl
  have hp : (i ≫ (shift z).left).pt a = w := by
    rw [Scheme.pt.pt_comp, ha, shift_pt, sub_self]
  let F : V →ₗ[ℂ] A.sch.hom.Tangent w := (i ≫ (shift z).left).relD hi hp
  let G : V →ₗ[ℂ] A.sch.hom.Tangent x := i.relD rfl rfl
  have hraw (v : V) (s : X.Raw) : (F v).raw s = (G v).raw ((shift z).left.rawMap s) := by
    calc
      (F v).raw s = v.raw ((i ≫ (shift z).left).rawMap s) := Scheme.Hom.relD_raw ..
      _ = v.raw (i.rawMap ((shift z).left.rawMap s)) := by rw [Scheme.Hom.comp_rawMap]; rfl
      _ = (G v).raw ((shift z).left.rawMap s) := (Scheme.Hom.relD_raw ..).symm
  have hws : w.support = image (0 : A.Point ℂ) := by
    change (Additive.toMul (0 : A.Point ℂ)).left _ = _
    exact congrArg (Additive.toMul (0 : A.Point ℂ)).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hxs : x.support = image z := by
    change ((reducedClosedSubschemeι D).pt a).support = image z
    rw [ha]
    change (Additive.toMul z).left _ = _
    exact congrArg (Additive.toMul z).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hout : (shift z).left x.support = w.support := by
    rw [hxs, hws, shift_image, sub_self]
  have hin : (shift (-z)).left w.support = x.support := by
    rw [hws, hxs, shift_image, zero_sub, neg_neg]
  have hmem (v : V) : F v ∈ tangentSpaceAt (D : Set X) z := by
    intro s hs
    rw [hraw]
    have h : LocalEquation X ((shift z).left '' (D : Set X)) w.support s := hws.symm ▸ hs
    exact (exists_tangent_lift_iff D a (G v)).mpr ⟨v, rfl⟩ _
      (h.pull (shift z).left hout (Set.mapsTo_image _ _))
  let L := F.codRestrict _ hmem
  have hcomp (s : X.Raw) : (shift (-z)).left.rawMap ((shift z).left.rawMap s) = s := by
    have hc := shift_comp_shift_neg (-z)
    rw [neg_neg] at hc
    have hc' : (shift (-z)).left ≫ (shift z).left = 𝟙 X := congrArg Over.Hom.left hc
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hc', Scheme.Hom.id_rawMap,
      RingHom.id_apply]
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩, fun v s ↦ ?_⟩
  · intro u v huv
    have eq : G u = G v := by
      apply Scheme.Hom.Tangent.ext_raw
      intro s
      have h := congrArg (fun k ↦ k.val.raw ((shift (-z)).left.rawMap s)) huv
      change (F u).raw _ = (F v).raw _ at h
      rw [hraw, hraw] at h
      have hc : (shift z).left ≫ (shift (-z)).left = 𝟙 X :=
        congrArg Over.Hom.left (shift_comp_shift_neg z)
      have he (r : X.Raw) : (shift z).left.rawMap ((shift (-z)).left.rawMap r) = r := by
        rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hc, Scheme.Hom.id_rawMap,
          RingHom.id_apply]
      rwa [he] at h
    apply Scheme.Hom.Tangent.dualPt_injective
    apply i.pt_injective
    have he (u : V) : (G u).dualPt = i.pt u.dualPt := Scheme.Hom.relD_dualPt ..
    exact (he u).symm.trans ((congrArg Scheme.Hom.Tangent.dualPt eq).trans (he v))
  · intro v
    have he : (shift (-z)).left.pt w = x := by
      change (shift (-z)).left.pt (schemePt (0 : A.Point ℂ)) = (reducedClosedSubschemeι D).pt a
      rw [ha, shift_pt, zero_sub, neg_neg]
    let t := (shift (-z)).left.relD (Over.w (shift (-z))) he v.val
    obtain ⟨u, hu⟩ := (exists_tangent_lift_iff D a t).mp (by
      intro s hs
      have ht : t.raw s = v.val.raw ((shift (-z)).left.rawMap s) := Scheme.Hom.relD_raw ..
      rw [ht]
      apply v.property
      rw [← hws]
      refine hs.pull (shift (-z)).left hin ?_
      rintro _ ⟨y, hy, rfl⟩
      rwa [shift_shift_neg_apply])
    refine ⟨u, Subtype.ext ?_⟩
    apply Scheme.Hom.Tangent.ext_raw
    intro s
    change (F u).raw s = v.val.raw s
    rw [hraw, show G u = t from hu]
    exact (Scheme.Hom.relD_raw ..).trans (congrArg v.val.raw (hcomp s))
  · change (F v).raw s = _
    exact Scheme.Hom.relD_raw ..

end SectionConjecture.Phase2.AllHigh
