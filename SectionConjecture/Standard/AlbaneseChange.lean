import SectionConjecture.Standard.PointedAlbanese

/-!
# Base change of the line-family characterization of Albanese maps

Compare the one-step and two-step pullbacks of the classifying group and its dual,
then transport the equation characterizing the map through this comparison.
-/

noncomputable section

namespace SectionConjecture.JacobianExistence

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp

section Tower

variable {S T U : Scheme.{0}} {g : U ⟶ T} {j : T ⟶ S} {j' : U ⟶ S}

/-- Factor a Cartesian group comparison through an intermediate base change.
The canonical pullback of the intermediate group gives a model of the total
base change, and the two total models are canonically isomorphic. -/
def cartFactorTower (h : g ≫ j = j') {D : AGp S} {D₁ : AGp T} {D₂ : AGp U}
    (e : Cart j D₁ D) (e' : Cart j' D₂ D) : Cart g D₂ D₁ :=
  let c := D₁.cart g
  let k := (c.comp e).cast h
  ((Cart.ofIso (e'.iso k)).comp c).cast (Category.id_comp g)

/-- The factor comparison recovers the original projection upon composition
with the intermediate projection. -/
@[reassoc]
theorem cartFactorTower_hom_comp (h : g ≫ j = j') {D : AGp S} {D₁ : AGp T} {D₂ : AGp U}
    (e : Cart j D₁ D) (e' : Cart j' D₂ D) :
    (cartFactorTower h e e').alg.hom ≫ e.alg.hom = e'.alg.hom := by
  let c := D₁.cart g
  let k := (c.comp e).cast h
  have hc := (e'.comm_iso k).alg.eq
  change ((e'.iso k).hom.alg.hom ≫ c.alg.hom) ≫ e.alg.hom = e'.alg.hom
  simpa only [k, Cart.cast_alg, Cart.comp_alg, SFT.Cart.cast_hom, SFT.Cart.comp_hom,
    AGp.id_alg, SFT.id_hom, Category.assoc, Category.comp_id] using hc

private theorem cart_comp_cast_eq (h : g ≫ j = j') {D : AGp S} {D₁ : AGp T} {D₂ : AGp U}
    (e : Cart j D₁ D) (e' : Cart j' D₂ D) (r : Cart g D₂ D₁)
    (hr : r.alg.hom ≫ e.alg.hom = e'.alg.hom) : (r.comp e).cast h = e' :=
  Cart.ext (SFT.Cart.ext hr)

/-- Lifting along the total field extension gives the same group homomorphism
as lifting successively along the two steps of the tower. -/
theorem liftMap_cartTower (h : g ≫ j = j') {C D : AGp S} {C₁ D₁ : AGp T} {C₂ D₂ : AGp U}
    (a : Cart j C₁ C) (d : Cart j D₁ D) (a' : Cart j' C₂ C) (d' : Cart j' D₂ D)
    (a₂₁ : Cart g C₂ C₁) (d₂₁ : Cart g D₂ D₁)
    (ha : a₂₁.alg.hom ≫ a.alg.hom = a'.alg.hom)
    (hd : d₂₁.alg.hom ≫ d.alg.hom = d'.alg.hom) (f : C ⟶ D) :
    a₂₁.liftMap d₂₁ (a.liftMap d f) = a'.liftMap d' f := by
  have hc := ((a₂₁.comm_liftMap d₂₁ (a.liftMap d f)).trans (a.comm_liftMap d f)).cast h
  rw [cart_comp_cast_eq h a a' a₂₁ ha, cart_comp_cast_eq h d d' d₂₁ hd] at hc
  exact hc.liftMap_eq.symm

/-- A bilinear line family pulled back along the total change of base agrees
with the family pulled back successively along both steps. -/
theorem bi_base_cartTower (h : g ≫ j = j') {C D : AGp S} {C₁ D₁ : AGp T} {C₂ D₂ : AGp U}
    (a : Cart j C₁ C) (d : Cart j D₁ D) (a' : Cart j' C₂ C) (d' : Cart j' D₂ D)
    (a₂₁ : Cart g C₂ C₁) (d₂₁ : Cart g D₂ D₁)
    (ha : a₂₁.alg.hom ≫ a.alg.hom = a'.alg.hom)
    (hd : d₂₁.alg.hom ≫ d.alg.hom = d'.alg.hom) (Q : Bi C D) :
    Q.base a' d' = (Q.base a d).base a₂₁ d₂₁ := by
  rw [← cart_comp_cast_eq h a a' a₂₁ ha, ← cart_comp_cast_eq h d d' d₂₁ hd,
    Bi.base_cast, Bi.base_comp]

end Tower

open CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

attribute [local implicit_reducible] SFT.prod

section Families

variable {k K : Type} [Field k] [Field K] {u : Sp K ⟶ Sp k}
  {X Y Z : SchFT k} {X' Y' Z' : SchFT K}

@[reassoc]
private theorem cartProd_fst (a : SFT.Cart u X' X) (c : SFT.Cart u Y' Y) :
    (a.prod c).hom ≫ pullback.fst X.π Y.π = pullback.fst X'.π Y'.π ≫ a.hom :=
  a.prod_fst c

@[reassoc]
private theorem cartProd_snd (a : SFT.Cart u X' X) (c : SFT.Cart u Y' Y) :
    (a.prod c).hom ≫ pullback.snd X.π Y.π = pullback.snd X'.π Y'.π ≫ c.hom :=
  a.prod_snd c

/-- Pullback of a line family along the product comparison commutes with
specializing the parameter along a compatible pair of maps. -/
theorem specializeLine_cartProd (a : SFT.Cart u X' X) (c : SFT.Cart u Y' Y)
    (d : SFT.Cart u Z' Z) {b : Y ⟶ Z} {b' : Y' ⟶ Z'} (hb : c.Comm d b' b)
    (P : Lines X (PicCore.over Z)) :
    specializeLine X' (toOver b') ((a.prod d).hom.picMap P) =
      (a.prod c).hom.picMap (specializeLine X (toOver b) P) := by
  simp only [specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, cartProd_fst]
    erw [changeParam_fst_assoc X' (toOver b'), changeParam_fst X (toOver b), cartProd_fst]
    rfl
  · simp only [Category.assoc, cartProd_snd]
    erw [changeParam_snd_assoc X' (toOver b'), changeParam_snd X (toOver b), cartProd_snd_assoc]
    change pullback.snd X'.π Y'.π ≫ b'.hom ≫ d.hom =
      pullback.snd X'.π Y'.π ≫ c.hom ≫ b.hom
    rw [hb.eq]

/-- Pullback of a line family along the product comparison commutes with
exchanging the two factors. -/
theorem swapLines_cartProd (a : SFT.Cart u X' X) (c : SFT.Cart u Y' Y)
    (P : Lines X (PicCore.over Y)) :
    (c.prod a).hom.picMap ((pullbackSymmetry Y.π X.π).hom.picMap P) =
      (pullbackSymmetry Y'.π X'.π).hom.picMap ((a.prod c).hom.picMap P) := by
  simp only [Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst,
      pullbackSymmetry_hom_comp_fst_assoc, cartProd_snd, cartProd_fst]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd,
      pullbackSymmetry_hom_comp_snd_assoc, cartProd_fst, cartProd_snd]

/-- Base change preserves the line-family characterization of the pointed
Albanese map. The two line families are transported by pullback along their
product comparisons, and the map is transported by Cartesian lifting. -/
theorem pointed_map_base_characterization {C J : AGp (Sp k)} {C' J' : AGp (Sp K)}
    (c : SFT.Cart u Y' Y) (a : AGp.Cart u C' C) (d : AGp.Cart u J' J)
    (Q : Bi C J) (P : Lines Y (PicCore.over C.alg)) (P' : Lines Y' (PicCore.over C'.alg))
    (hP : P' = (c.prod a.alg).hom.picMap P)
    (b : Y ⟶ J.alg)
    (hb : specializeLine C.alg (toOver b) Q = (pullbackSymmetry C.alg.π Y.π).hom.picMap P) :
    specializeLine C'.alg (toOver (c.liftMap d.alg b)) (Q.base a d) =
      (pullbackSymmetry C'.alg.π Y'.π).hom.picMap P' := by
  change specializeLine C'.alg (toOver (c.liftMap d.alg b)) ((a.alg.prod d.alg).hom.picMap Q) = _
  rw [specializeLine_cartProd a.alg c d.alg (c.comm_liftMap d.alg b), hb, hP]
  exact swapLines_cartProd c a.alg P

end Families

variable {k L L' : Type} [Field k] [Field L] [Field L']
variable {j : Sp L ⟶ Sp k} {g : Sp L' ⟶ Sp L} {j' : Sp L' ⟶ Sp k}
variable {Y : SchFT L} {Y' : SchFT L'}

/-- The pointed Albanese maps commute with the comparison of two coefficient
fields when the corresponding Picard families are related by pullback.
The condition on the families identifies the normalization at the chosen points. -/
theorem pointed_albanese_base_change (h : g ≫ j = j') (c : SFT.Cart g Y' Y)
    {E C J : AGp (Sp k)} (i : C ⟶ E) {Q : Bi C J} (q : IsDual C J Q)
    {J₁ : AGp (Sp L)} {J₂ : AGp (Sp L')} (w : AGp.Cart j J₁ J) (w' : AGp.Cart j' J₂ J)
    (P : Lines Y (PicCore.over (E.baseChange j).alg))
    (P' : Lines Y' (PicCore.over (E.baseChange j').alg))
    (hP : P' = (c.prod (cartFactorTower h (E.cart j) (E.cart j')).alg).hom.picMap P)
    (b : Y ⟶ J₁.alg) (b' : Y' ⟶ J₂.alg)
    (hbQ : specializeLine (C.baseChange j).alg (toOver b) (Q.base (C.cart j) w) =
      (pullbackSymmetry (C.baseChange j).alg.π Y.π).hom.picMap
        (specializeLine Y (toOver ((C.cart j).liftMap (E.cart j) i).alg) P))
    (hbQ' : specializeLine (C.baseChange j').alg (toOver b') (Q.base (C.cart j') w') =
      (pullbackSymmetry (C.baseChange j').alg.π Y'.π).hom.picMap
        (specializeLine Y' (toOver ((C.cart j').liftMap (E.cart j') i).alg) P')) :
    c.hom ≫ b.hom ≫ w.alg.hom = b'.hom ≫ w'.alg.hom := by
  let rC := cartFactorTower h (C.cart j) (C.cart j')
  let rE := cartFactorTower h (E.cart j) (E.cart j')
  let rJ := cartFactorTower h w w'
  let i₁ := (C.cart j).liftMap (E.cart j) i
  let i₂ := (C.cart j').liftMap (E.cart j') i
  have hiLift : rC.liftMap rE i₁ = i₂ := liftMap_cartTower h _ _ _ _ rC rE
    (cartFactorTower_hom_comp h _ _) (cartFactorTower_hom_comp h _ _) i
  have hiComm : rC.alg.Comm rE.alg i₂.alg i₁.alg := by
    rw [← hiLift]
    exact (rC.comm_liftMap rE i₁).alg
  let P₁ := specializeLine Y (toOver i₁.alg) P
  let P₁' := specializeLine Y' (toOver i₂.alg) P'
  have hP₁ : P₁' = (c.prod rC.alg).hom.picMap P₁ := by
    change specializeLine Y' (toOver i₂.alg) P' = (c.prod rC.alg).hom.picMap P₁
    rw [hP]
    exact specializeLine_cartProd c rC.alg rE.alg hiComm P
  have hQ : Q.base (C.cart j') w' = (Q.base (C.cart j) w).base rC rJ :=
    bi_base_cartTower h _ _ _ _ rC rJ
      (cartFactorTower_hom_comp h _ _) (cartFactorTower_hom_comp h _ _) Q
  have hbLift := pointed_map_base_characterization c rC rJ (Q.base (C.cart j) w) P₁ P₁' hP₁ b hbQ
  rw [← hQ] at hbLift
  have hsame := hbLift.trans hbQ'.symm
  have hb_eq : c.liftMap rJ.alg b = b' := by
    let r := (q.base (C.cart j') w').rep
    have hu := r.universal _ (Neutral.specialize r.neutral (toOver b'))
      (r.based.specialize (toOver b'))
    exact SFT.Hom.ext (congrArg Over.Hom.left (hu.unique hsame rfl))
  calc
    c.hom ≫ b.hom ≫ w.alg.hom =
        ((c.liftMap rJ.alg b).hom ≫ rJ.alg.hom) ≫ w.alg.hom := by
      rw [SFT.Cart.liftMap_hom, Category.assoc]
    _ = b'.hom ≫ w'.alg.hom := by
      rw [Category.assoc, hb_eq, cartFactorTower_hom_comp]

end SectionConjecture.JacobianExistence
