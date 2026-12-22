import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.AbelianVariety.Product

/-!
# Products of abelian varieties for Proposition 7.4

The underlying scheme over k is the categorical product. We use the
properness and geometric integrality furnished by TauCeti, with the
componentwise group object to simplify evaluation on points.
-/

open CategoryTheory AlgebraicGeometry SAV
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MonObj

open TauCeti.AlgebraicGeometry.AbelianVariety (prod_toOver)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A B : AbVar k}
  {L : Type} [CommRing L] [Algebra k L]

/-- The product over k. -/
def _root_.SAV.AbVar.prod (A B : AbVar k) : AbVar k where
  sch := A.sch ⊗ B.sch
  proper := by
    change IsProper (A.toTC.toOver ⊗ B.toTC.toOver).hom
    rw [← prod_toOver]
    infer_instance
  integral := by
    change GeometricallyIntegral (A.toTC.toOver ⊗ B.toTC.toOver).hom
    rw [← prod_toOver]
    infer_instance

def prodPoint (x : A.Point L) (y : B.Point L) : (A.prod B).Point L :=
  Additive.ofMul (lift (Additive.toMul x) (Additive.toMul y))

/-- Natural additive equivalence for points on a product. -/
def prodEquiv (A B : AbVar k) (L : Type) [CommRing L] [Algebra k L] :
    (A.prod B).Point L ≃+ A.Point L × B.Point L where
  toFun z := (Additive.ofMul (Additive.toMul z ≫ fst A.sch B.sch),
    Additive.ofMul (Additive.toMul z ≫ snd A.sch B.sch))
  invFun xy := prodPoint xy.1 xy.2
  left_inv z := congrArg Additive.ofMul (lift_comp_fst_snd
    (show spec k L ⟶ A.sch ⊗ B.sch from Additive.toMul z))
  right_inv xy := Prod.ext
    (congrArg Additive.ofMul (lift_fst (Additive.toMul xy.1) (Additive.toMul xy.2)))
    (congrArg Additive.ofMul (lift_snd (Additive.toMul xy.1) (Additive.toMul xy.2)))
  map_add' z w := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp
      (show spec k L ⟶ A.sch ⊗ B.sch from Additive.toMul z)
      (show spec k L ⟶ A.sch ⊗ B.sch from Additive.toMul w)
      (fst A.sch B.sch)))
    (congrArg Additive.ofMul (MonObj.mul_comp
      (show spec k L ⟶ A.sch ⊗ B.sch from Additive.toMul z)
      (show spec k L ⟶ A.sch ⊗ B.sch from Additive.toMul w)
      (snd A.sch B.sch)))

@[simp] lemma prodEquiv_symm (x : A.Point L) (y : B.Point L) :
    (prodEquiv A B L).symm (x, y) = prodPoint x y := rfl

@[simp] lemma prodEquiv_prodPoint (x : A.Point L) (y : B.Point L) :
    prodEquiv A B L (prodPoint x y) = (x, y) := (prodEquiv A B L).apply_symm_apply (x, y)

@[simp] lemma prodPoint_zero :
    prodPoint (0 : A.Point L) (0 : B.Point L) = 0 :=
  (prodEquiv A B L).symm.map_zero

lemma prodPoint_add (x x' : A.Point L) (y y' : B.Point L) :
    prodPoint (x + x') (y + y') = prodPoint x y + prodPoint x' y' :=
  (prodEquiv A B L).symm.map_add (x, y) (x', y')

lemma prodPoint_smul (x : A.Point L) (y : B.Point L) (n : ℕ) :
    prodPoint (n • x) (n • y) = n • prodPoint x y :=
  map_nsmul (prodEquiv A B L).symm n (x, y)

@[simp] lemma map_prodPoint {M : Type} [CommRing M] [Algebra k M] (e : L →ₐ[k] M)
    (x : A.Point L) (y : B.Point L) :
    (A.prod B).map e (prodPoint x y) = prodPoint (A.map e x) (B.map e y) :=
  congrArg Additive.ofMul (comp_lift (specMap e) (Additive.toMul x) (Additive.toMul y))

end
end SectionConjecture.AV
