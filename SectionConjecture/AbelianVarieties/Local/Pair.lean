import SectionConjecture.AbelianVarieties.Local.Readout

/-!
# Pointwise addition and subtraction on a tensor product

The affine source need not be a chart of the group. This allows us to
use the affine presentation in the properness lemma.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {I : Type} {u : Ultrafilter I}

open scoped MonObj TensorProduct
open Algebra.TensorProduct

variable {G : AbVar k}

def pair (x y : R →ₐ[k] L) : (R ⊗[k] R) →ₐ[k] L :=
  lift x y (fun _ _ => Commute.all _ _)

@[simp] lemma pair_tmul (x y : R →ₐ[k] L) (r s : R) :
    pair x y (r ⊗ₜ[k] s) = x r * y s := lift_tmul _ _ _ _ _

@[simp] lemma pair_left (x y : R →ₐ[k] L) : (pair x y).comp includeLeft = x := by
  ext r
  change pair x y (r ⊗ₜ[k] 1) = _
  rw [pair_tmul, map_one, mul_one]

@[simp] lemma pair_right (x y : R →ₐ[k] L) : (pair x y).comp includeRight = y := by
  ext r
  change pair x y (1 ⊗ₜ[k] r) = _
  rw [pair_tmul, map_one, one_mul]

theorem pair_tendsto {x y : I → R →ₐ[k] L} {a b : R →ₐ[k] L} {l : Filter I}
    (hx : ∀ r, Tendsto (fun i => x i r) l (𝓝 (a r)))
    (hy : ∀ r, Tendsto (fun i => y i r) l (𝓝 (b r))) (t : R ⊗[k] R) :
    Tendsto (fun i => pair (x i) (y i) t) l (𝓝 (pair a b t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul r s => simp only [pair_tmul]; exact (hx r).mul (hy s)
  | add s t hs ht => simp only [map_add]; exact hs.add ht

def addPlot (f : spec k R ⟶ G.sch) : spec k (R ⊗[k] R) ⟶ G.sch :=
  (specMap includeLeft ≫ f) * (specMap includeRight ≫ f)

def subPlot (f : spec k R ⟶ G.sch) : spec k (R ⊗[k] R) ⟶ G.sch :=
  (specMap includeLeft ≫ f) / (specMap includeRight ≫ f)

theorem addPlot_at (f : spec k R ⟶ G.sch) (x y : R →ₐ[k] L) :
    specMap (pair x y) ≫ addPlot (G := G) f =
      (specMap x ≫ f) * (specMap y ≫ f) := by
  rw [addPlot, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    ← SAV.specMap_comp, ← SAV.specMap_comp, pair_left, pair_right]

theorem subPlot_at (f : spec k R ⟶ G.sch) (x y : R →ₐ[k] L) :
    specMap (pair x y) ≫ subPlot (G := G) f =
      (specMap x ≫ f) / (specMap y ≫ f) := by
  rw [subPlot, GrpObj.comp_div, ← Category.assoc, ← Category.assoc,
    ← SAV.specMap_comp, ← SAV.specMap_comp, pair_left, pair_right]

/-- Evaluating a readout at the central pair gives exactly the origin
homomorphism, independently of the presentation used. -/
lemma Readout.at_center {O : OriginChart G} {F : spec k R ⟶ G.sch} {a : R →ₐ[k] L}
    (c : Readout O F a) (ha : specMap a ≫ F = Additive.toMul (0 : G.Point L)) :
    c.get a = O.atZero L := by
  apply O.toChart.point_injective
  rw [O.point_atZero]
  exact congrArg Additive.ofMul ((c.point a c.nonzero).trans ha)

end
end SectionConjecture.AV.Local
