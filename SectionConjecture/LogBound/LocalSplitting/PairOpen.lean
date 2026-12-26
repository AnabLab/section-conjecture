import SectionConjecture.AbelianVarieties.Points
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-!
# Open charts on the pair of ordinary arguments

Trperiod 982–1013. The tensor of the two principal charts is open
in the scheme product. Further principal restrictions, for addition
and the translated section, retain the open immersion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open AlgebraicGeometry CategoryTheory Limits SAV AV
open scoped TensorProduct
open Algebra.TensorProduct

variable {k : Type} [Field k] {G : AbVar k} (O : OriginChart G)
  {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (l r : O.R →ₐ[k] A)

/-- The pair of points in the scheme product over the ground field. -/
def pairMap : Sp A ⟶ pullback G.sch.hom G.sch.hom :=
  pullback.lift (Sp.map l.toRingHom ≫ O.inclusion.left)
    (Sp.map r.toRingHom ≫ O.inclusion.left)
    ((Over.w (specMap l ≫ O.inclusion)).trans (Over.w (specMap r ≫ O.inclusion)).symm)

/-- The first projection reads the ordinary point. -/
theorem pairMap_fst :
    pairMap O l r ≫ pullback.fst _ _ = Sp.map l.toRingHom ≫ O.inclusion.left :=
  pullback.lift_fst ..

/-- The second projection reads the independent perturbation. -/
theorem pairMap_snd :
    pairMap O l r ≫ pullback.snd _ _ = Sp.map r.toRingHom ≫ O.inclusion.left :=
  pullback.lift_snd ..

/-- The map to the pair is over the given field. -/
theorem pairMap_base :
    pairMap O l r ≫ pullback.snd _ _ ≫ G.sch.hom = Sp.map (algebraMap k A) := by
  rw [← Category.assoc, pairMap_snd]
  exact Over.w (specMap r ≫ O.inclusion)

/-- The first projection takes the specified chart point to zero. -/
theorem pairMap_origin_left (q : A →ₐ[k] k) (hl : q.comp l = O.origin) :
    Sp.map q.toRingHom ≫ pairMap O l r ≫ pullback.fst _ _ =
      (Additive.toMul (0 : G.Point k)).left := by
  rw [pairMap_fst, ← Category.assoc, ← Sp.map_comp]
  change (Additive.toMul (O.toChart.point (q.comp l))).left = _
  rw [hl, O.point_origin]

/-- The second projection takes the specified chart point to zero. -/
theorem pairMap_origin_right (q : A →ₐ[k] k) (hr : q.comp r = O.origin) :
    Sp.map q.toRingHom ≫ pairMap O l r ≫ pullback.snd _ _ =
      (Additive.toMul (0 : G.Point k)).left := by
  rw [pairMap_snd, ← Category.assoc, ← Sp.map_comp]
  change (Additive.toMul (O.toChart.point (q.comp r))).left = _
  rw [hr, O.point_origin]

private theorem inclusion_comp (m : A →ₐ[k] B) :
    Sp.map (m.comp l).toRingHom ≫ O.inclusion.left =
      Sp.map m.toRingHom ≫ Sp.map l.toRingHom ≫ O.inclusion.left := by
  rw [← Category.assoc, ← Sp.map_comp]
  rfl

/-- The product of two open subcharts is open in the scheme product. -/
theorem pairMap_tensor (s : O.R →ₐ[k] B)
    [IsOpenImmersion (Sp.map l.toRingHom)] [IsOpenImmersion (Sp.map s.toRingHom)] :
    IsOpenImmersion (pairMap O (includeLeft.comp l) (includeRight.comp s)
      (A := A ⊗[k] B)) := by
  let i := Sp.map l.toRingHom ≫ O.inclusion.left
  let j := Sp.map s.toRingHom ≫ O.inclusion.left
  have hi : Sp.map (algebraMap k A) ≫ 𝟙 (Sp k) = i ≫ G.sch.hom := by
    rw [Category.comp_id]
    exact (Over.w (specMap l ≫ O.inclusion)).symm
  have hj : Sp.map (algebraMap k B) ≫ 𝟙 (Sp k) = j ≫ G.sch.hom := by
    rw [Category.comp_id]
    exact (Over.w (specMap s ≫ O.inclusion)).symm
  let P := pullback.map _ _ _ _ i j (𝟙 (Sp k)) hi hj
  have h : pairMap O (includeLeft.comp l) (includeRight.comp s) (A := A ⊗[k] B) =
      (Sp.pb_tensor k A B).isoPullback.hom ≫ P := by
    apply pullback.hom_ext
    · rw [pairMap_fst, Category.assoc]
      unfold P
      rw [pullback.map, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
      exact inclusion_comp O l (includeLeft : A →ₐ[k] A ⊗[k] B)
    · rw [pairMap_snd, Category.assoc]
      unfold P
      rw [pullback.map, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
      exact inclusion_comp O s (includeRight : B →ₐ[k] A ⊗[k] B)
  rw [h]
  unfold P i j
  infer_instance

/-- Restrict each argument to a principal neighbourhood independently. -/
theorem pairMap_principal (f g : O.R) :
    let i := IsScalarTower.toAlgHom k O.R (Localization.Away f)
    let j := IsScalarTower.toAlgHom k O.R (Localization.Away g)
    IsOpenImmersion (pairMap O (includeLeft.comp i) (includeRight.comp j)
      (A := Localization.Away f ⊗[k] Localization.Away g)) := by
  intro i j
  have : IsOpenImmersion (Sp.map i.toRingHom) := by
    change IsOpenImmersion (Sp.map (algebraMap O.R (Localization.Away f)))
    unfold Sp.map
    infer_instance
  have : IsOpenImmersion (Sp.map j.toRingHom) := by
    change IsOpenImmersion (Sp.map (algebraMap O.R (Localization.Away g)))
    unfold Sp.map
    infer_instance
  exact pairMap_tensor O i j

variable {O l r}

/-- A further open restriction of the pair chart preserves openness. -/
theorem pairMap_comp (h : IsOpenImmersion (pairMap O l r)) (m : A →ₐ[k] B)
    [IsOpenImmersion (Sp.map m.toRingHom)] :
    IsOpenImmersion (pairMap O (m.comp l) (m.comp r)) := by
  have e : pairMap O (m.comp l) (m.comp r) = Sp.map m.toRingHom ≫ pairMap O l r := by
    apply pullback.hom_ext
    · rw [pairMap_fst, Category.assoc, pairMap_fst, ← Category.assoc, ← Sp.map_comp]
      rfl
    · rw [pairMap_snd, Category.assoc, pairMap_snd, ← Category.assoc, ← Sp.map_comp]
      rfl
  rw [e]
  infer_instance

/-- Restricting the pair chart by one further denominator. -/
theorem pairMap_away (h : IsOpenImmersion (pairMap O l r)) (e : A) :
    let m := IsScalarTower.toAlgHom k A (Localization.Away e)
    IsOpenImmersion (pairMap O (m.comp l) (m.comp r)) := by
  intro m
  have : IsOpenImmersion (Sp.map m.toRingHom) := by
    change IsOpenImmersion (Sp.map (algebraMap A (Localization.Away e)))
    unfold Sp.map
    infer_instance
  exact pairMap_comp h m

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
