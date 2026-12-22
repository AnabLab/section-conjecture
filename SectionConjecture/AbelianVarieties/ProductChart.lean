import SectionConjecture.AbelianVarieties.Product
import Mathlib.AlgebraicGeometry.Pullbacks
import SectionConjecture.AbelianVarieties.Logarithm

/-!
# Product charts for joint logarithms

The algebra of the product chart is the tensor product of the two
coordinate rings. The chart obtained this way is an actual open
immersion into the product abelian variety.
-/

open CategoryTheory AlgebraicGeometry SAV
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped MonObj TensorProduct
open CategoryTheory.Limits (pullback)
open Algebra.TensorProduct (includeLeft includeRight)

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A B : AbVar k}
  {L : Type} [Field L] [Algebra k L]

def specProd (k R S : Type) [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] :
    spec k (R ⊗[k] S) ⟶ spec k R ⊗ spec k S :=
  lift (specMap includeLeft) (specMap includeRight)

theorem specProd_left (R S : Type) [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] :
    (specProd k R S).left = (pullbackSpecIso k R S).inv := by
  have hf : specProd k R S ≫ fst _ _ =
      specMap (includeLeft : R →ₐ[k] R ⊗[k] S) := lift_fst _ _
  have hg : specProd k R S ≫ snd _ _ =
      specMap (includeRight : S →ₐ[k] R ⊗[k] S) := lift_snd _ _
  apply pullback.hom_ext
  · refine Eq.trans ?_ (pullbackSpecIso_inv_fst k R S).symm
    exact congrArg (fun h : spec k (R ⊗[k] S) ⟶ spec k R => h.left) hf
  · refine Eq.trans ?_ (pullbackSpecIso_inv_snd k R S).symm
    exact congrArg (fun h : spec k (R ⊗[k] S) ⟶ spec k S => h.left) hg

theorem prod_open (C : Chart A) (D : Chart B) :
    IsOpenImmersion (C.inclusion ⊗ₘ D.inclusion).left := by
  rw [Over.tensorHom_left]
  exact IsOpenImmersion.pullbackMap C.isOpen D.isOpen C.inclusion.w.symm D.inclusion.w.symm

/-- The product of two affine charts. -/
def Chart.prod (C : Chart A) (D : Chart B) : Chart (A.prod B) where
  R := C.R ⊗[k] D.R
  inclusion := specProd k C.R D.R ≫ (C.inclusion ⊗ₘ D.inclusion)
  isOpen := by
    have h : IsOpenImmersion (specProd k C.R D.R).left := by
      rw [specProd_left]
      infer_instance
    have := prod_open C D
    exact IsOpenImmersion.comp (specProd k C.R D.R).left (C.inclusion ⊗ₘ D.inclusion).left

variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

@[simp] lemma productMap_tmul (x : R →ₐ[k] L) (y : S →ₐ[k] L) (r : R) (s : S) :
    Algebra.TensorProduct.productMap x y (r ⊗ₜ[k] s) = x r * y s :=
  Algebra.TensorProduct.lift_tmul x y (fun _ _ => Commute.all _ _) r s

lemma productMap_left (x : R →ₐ[k] L) (y : S →ₐ[k] L) :
    (Algebra.TensorProduct.productMap x y).comp includeLeft = x := by
  ext r
  change Algebra.TensorProduct.productMap x y (r ⊗ₜ[k] 1) = _
  rw [productMap_tmul, map_one, mul_one]

lemma productMap_right (x : R →ₐ[k] L) (y : S →ₐ[k] L) :
    (Algebra.TensorProduct.productMap x y).comp includeRight = y := by
  ext s
  change Algebra.TensorProduct.productMap x y (1 ⊗ₜ[k] s) = _
  rw [productMap_tmul, map_one, one_mul]

theorem Chart.prod_point (C : Chart A) (D : Chart B) (x : C.R →ₐ[k] L) (y : D.R →ₐ[k] L) :
    (C.prod D).point (Algebra.TensorProduct.productMap x y) = prodPoint (C.point x) (D.point y) := by
  apply congrArg Additive.ofMul
  change specMap (Algebra.TensorProduct.productMap x y) ≫ specProd k C.R D.R ≫
    (C.inclusion ⊗ₘ D.inclusion) = lift (specMap x ≫ C.inclusion) (specMap y ≫ D.inclusion)
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, specProd, lift_fst_assoc, lift_fst]
    rw [← Category.assoc, ← SAV.specMap_comp, productMap_left]
  · simp only [Category.assoc, tensorHom_snd, specProd, lift_snd_assoc, lift_snd]
    rw [← Category.assoc, ← SAV.specMap_comp, productMap_right]

/-- Origin chart on the product. -/
def OriginChart.prod (C : OriginChart A) (D : OriginChart B) : OriginChart (A.prod B) where
  toChart := C.toChart.prod D.toChart
  origin := Algebra.TensorProduct.productMap C.origin D.origin
  point_origin := (Chart.prod_point C.toChart D.toChart C.origin D.origin).trans
    (by rw [C.point_origin, D.point_origin, prodPoint_zero])

end
end SectionConjecture.AV
