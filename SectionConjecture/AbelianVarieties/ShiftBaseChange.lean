import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.Foundations.AbVarBaseChange

/-! # Translation and points under extension of the base field -/

open CategoryTheory AlgebraicGeometry Limits SAV
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

variable {k L : Type} [Field k] [Field L] [Algebra k L] {G : AbVar k}

/-- The projection from a base change commutes with translation by a rational point. -/
theorem shift_baseChange_apply (z : G.Point k) (p : (G.baseChange L).sch.left) :
    pullback.fst G.sch.hom (baseMap k L)
        ((shift (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z))).left p) =
      (shift z).left (pullback.fst G.sch.hom (baseMap k L) p) := by
  let F := Over.pullback (baseMap k L)
  let zL := toBaseChange (k := L) G (G.map (Algebra.ofId k L) z)
  have hconstant : F.map (base G ≫ Additive.toMul z) =
      base (G.baseChange L) ≫ Additive.toMul zL := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift
          (pullback.fst G.sch.hom (baseMap k L) ≫ (base G ≫ Additive.toMul z).left)
          (pullback.snd G.sch.hom (baseMap k L)) _ ≫ pullback.fst G.sch.hom (baseMap k L) = _
      rw [pullback.lift_fst, Over.comp_left, Over.comp_left]
      erw [Category.assoc, toBaseChange_fst]
      change pullback.fst G.sch.hom (baseMap k L) ≫ G.sch.hom ≫ (Additive.toMul z).left =
        pullback.snd G.sch.hom (baseMap k L) ≫ baseMap k L ≫ (Additive.toMul z).left
      simp only [← Category.assoc, pullback.condition]
    · exact (Over.w (F.map (base G ≫ Additive.toMul z))).trans
        (Over.w (base (G.baseChange L) ≫ Additive.toMul zL)).symm
  have hid : F.map (𝟙 G.sch) = 𝟙 (G.baseChange L).sch := F.map_id _
  have hshift : F.map (shift z) = shift zL := by
    simp only [shift, div_eq_mul_inv, Functor.map_mul, Functor.map_inv', hid, hconstant]
    rfl
  have hprojection : (F.map (shift z)).left ≫ pullback.fst G.sch.hom (baseMap k L) =
      pullback.fst G.sch.hom (baseMap k L) ≫ (shift z).left := by
    change pullback.lift (pullback.fst G.sch.hom (baseMap k L) ≫ (shift z).left)
      (pullback.snd G.sch.hom (baseMap k L)) _ ≫ pullback.fst G.sch.hom (baseMap k L) = _
    rw [pullback.lift_fst]
  rw [hshift] at hprojection
  exact congrArg (fun f : (G.baseChange L).sch.left ⟶ G.sch.left => f p) hprojection

/-- The projection sends the image of a base-changed rational point to its original image. -/
theorem image_baseChange_point (z : G.Point k) :
    pullback.fst G.sch.hom (baseMap k L)
        (image (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z))) = image z := by
  rw [← image_map (Algebra.ofId k L) z]
  change ((Additive.toMul (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z))).left ≫
    pullback.fst G.sch.hom (baseMap k L)) (default : PrimeSpectrum L) = _
  rw [toBaseChange_fst]
  rfl

/-- A coset can be translated from any of its points. -/
theorem Subvariety.coset_eq_of_mem [IsAlgClosed k] (H : Subvariety G) (z x : G.Point k)
    (hx : image x ∈ (shift z).left ⁻¹' H.carrier) :
    (shift z).left ⁻¹' H.carrier = (shift x).left ⁻¹' H.carrier := by
  have he (u p : G.Point k) : image p ∈ (shift u).left ⁻¹' H.carrier ↔ p - u ∈ H.points := by
    rw [Set.mem_preimage, shift_image, Subvariety.mem_points]
  have h (u : G.Point k) := H.closed.preimage (shift u).left.continuous
  rw [he] at hx
  refine Set.Subset.antisymm (closed_subset_of_points (h z) (h x) fun p hp => ?_)
    (closed_subset_of_points (h x) (h z) fun p hp => ?_)
  · rw [he] at hp ⊢
    simpa only [sub_sub_sub_cancel_right] using H.points.sub_mem hp hx
  · rw [he] at hp ⊢
    simpa only [sub_add_sub_cancel] using H.points.add_mem hp hx

/-- A translated subgroup pulls back to the corresponding translate. -/
theorem preimage_shift_baseChange (z : G.Point k) {H : Subvariety G}
    {H' : Subvariety (G.baseChange L)}
    (hH' : H'.carrier = (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' H.carrier) :
    (pullback.fst G.sch.hom (baseMap k L)) ⁻¹' ((shift z).left ⁻¹' H.carrier) =
      (shift (toBaseChange (k := L) G (G.map (Algebra.ofId k L) z))).left ⁻¹' H'.carrier := by
  rw [hH']
  ext p
  exact (congrArg (· ∈ H.carrier) (shift_baseChange_apply z p (L := L))).symm.to_iff

end SectionConjecture.AV
