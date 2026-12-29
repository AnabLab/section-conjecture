import SectionConjecture.Phase2.AllHigh.TangentImage

/-! # Tangent space of an abelian subvariety at the origin -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory SAV
open OAI.AlgebraicGeometry.Stratification.Basic
open scoped MonObj

namespace SectionConjecture.Phase2.AllHigh

open AV

/-- The tangent space at the origin of the carrier of an abelian subvariety is the
image of its Lie algebra under the differential of the inclusion, as used in §3,
`lem:ax-product`, of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
theorem tangentSpaceAt_carrier_zero {P : AbVar ℂ} (B : AV.Subvariety P)
    (hb : Represented (B.embed (K := ℂ))) :
    tangentSpaceAt B.carrier 0 = LinearMap.range (lieMap hb) := by
  let a : (reducedClosedSubscheme B.support).pt ℂ := schemePt (0 : B.variety.Point ℂ)
  have hemb (x : B.variety.Point ℂ) :
      Additive.toMul (B.embed x) = Additive.toMul x ≫ B.varietyInclusion := rfl
  have ha : (reducedClosedSubschemeι B.support).pt a = schemePt (0 : P.Point ℂ) :=
    pt_schemePt_zero hemb
  obtain ⟨e, he⟩ := exists_tangentSpaceAt_equiv_reduced B.support (0 : P.Point ℂ) a ha
  have hshift : shift (0 : P.Point ℂ) = 𝟙 P.sch := by
    change (𝟙 P.sch) / (base P ≫ 1) = _
    rw [MonObj.comp_one, div_one]
  have hLie (v : LieC B.variety) : (e v).val = lieMap hb v := by
    apply Scheme.Hom.Tangent.ext_raw
    intro s
    have hv := he v s
    rw [hshift, Over.id_left, Category.comp_id] at hv
    exact hv.trans (lieMap_raw hb hemb v s).symm
  ext v
  constructor
  · intro hv
    let x : tangentSpaceAt (B.support : Set P.sch.left) (0 : P.Point ℂ) := ⟨v, hv⟩
    exact ⟨e.symm x, (hLie (e.symm x)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply x))⟩
  · rintro ⟨u, rfl⟩
    exact (hLie u) ▸ (e u).property

end SectionConjecture.Phase2.AllHigh
