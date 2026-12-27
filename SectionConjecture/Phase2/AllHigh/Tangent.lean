import SectionConjecture.Phase2.AllHigh.LinearAlgebra
import SectionConjecture.Phase2.HighProjection.Differential

/-!
# Tangent positivity on a product of subvarieties

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `03-tangent.tex`) attaches to a
product `Z = ∏ Z_l` of subvarieties of abelian varieties and to a complex linear map `g` on the
Lie algebra of the ambient product the number `P_Z(g) = ∫_Z (g^* ω)^(dim Z)`
(`eq:tangent-integral`). It is nonnegative, and it is positive if and only if `g` is injective on
the tangent space of `Z` at some smooth point. This file states positivity in the second form, so
no integral is needed. All factors lie in one abelian variety `G`, as in `PrefixSequence.lean`.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k}

/-- The complex tangent space of the reduced closed subset `Z` at the rational point `z`, moved to
the origin by the translation `p ↦ p - z`. It consists of the tangent vectors of `G` at the origin
which kill every function that is regular near the origin and vanishes on `Z - z` there. A regular
function `s` vanishes at `p` if its germ `s p` is not a unit of the local ring. -/
def tangentSpaceAt (Z : Set G.sch.left) (z : G.Point k) : Submodule ℂ (LieC G) where
  carrier := {v | ∀ s : G.sch.left.Raw,
    (∀ᶠ p in 𝓝 (image (0 : G.Point k)),
      G.sch.left.RegAt p s ∧ (p ∈ (shift z).left '' Z → ¬ IsUnit (s p))) → v.raw s = 0}
  zero_mem' s _ := Scheme.Hom.Tangent.zero_raw s
  add_mem' {v w} hv hw s hs := by
    rw [Scheme.Hom.Tangent.add_raw, hv s hs, hw s hs, add_zero]
  smul_mem' c v hv s hs := by
    rw [Scheme.Hom.Tangent.smul_raw, hv s hs, mul_zero]

/-- A larger set has the larger tangent space. -/
theorem tangentSpaceAt_mono {Z Z' : Set G.sch.left} (h : Z ⊆ Z') (z : G.Point k) :
    tangentSpaceAt Z z ≤ tangentSpaceAt Z' z := fun _ hv s hs =>
  hv s (hs.mono fun _ hp => ⟨hp.1, fun hpZ => hp.2 (Set.image_mono h hpZ)⟩)

/-- The rational point `z` is a smooth point of the reduced irreducible closed subset `Z`: it lies
on `Z`, and the tangent space there has the dimension of `Z`. -/
def IsSmoothPoint (Z : Set G.sch.left) (z : G.Point k) : Prop :=
  image z ∈ Z ∧ (Module.finrank ℂ (tangentSpaceAt Z z) : WithBot ℕ∞) = topologicalKrullDim Z

/-- The linear map `g` is injective on the tangent space of the product `∏ Z l` at some smooth
point. For irreducible closed `Z l` this says that `P_Z(g) > 0` in `eq:tangent-integral` of §3 of
*The Abelian Zilber–Pink Conjecture* (`03-tangent.tex`, lines 137–160). The smooth point may be
taken rational over the algebraically closed field `k`: the smooth points where `g` is injective
on the tangent space form a Zariski open subset of `Z(ℂ)`, and `Z(k)` is dense there. -/
def TangentInjective {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Z : Fin s → Set G.sch.left) (g : (Fin s → LieC G) →ₗ[ℂ] E) : Prop :=
  ∃ z : Fin s → G.Point k, (∀ l, IsSmoothPoint (Z l) (z l)) ∧
    ∀ v : Fin s → LieC G, (∀ l, v l ∈ tangentSpaceAt (Z l) (z l)) → g v = 0 → v = 0

/-- The differentials of a family of endomorphisms, as a matrix of linear maps. The name keeps
this family folded, so that the kernel need not unfold tangent spaces to compare its values. -/
def lieEntry {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) (l j : Fin s) : LieC G →ₗ[ℂ] LieC G :=
  lieMap (hF a l j)

/-- The value of `lieEntry`. -/
theorem lieEntry_eq {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) (l j : Fin s) :
    lieEntry F hF a l j = lieMap (hF a l j) := rfl

/-- The action of the real matrix `∑ a, q a • F a` of endomorphisms on the Lie algebra of the
product `G ^ s`. -/
def lieMatrix {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) :
    (Fin s → LieC G) →ₗ[ℂ] (Fin s → LieC G) :=
  matrixMap (lieEntry F hF) fun a => (q a : ℂ)

/-- The value of `lieMatrix`. -/
theorem lieMatrix_apply {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) (v : Fin s → LieC G) (l : Fin s) :
    lieMatrix F hF q v l = ∑ a, ∑ j, (q a : ℂ) • lieMap (hF a l j) (v j) := by
  have h : lieMatrix F hF q = matrixMap (lieEntry F hF) fun a => (q a : ℂ) := rfl
  rw [h, matrixMap_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [lieEntry_eq]

/-- Positivity of `P_Z(∑ a, q a • F a)` for every subproduct `Z = ∏ Z l` of the parents `Y l`
through the marked points `y l`. This is the conclusion of the first part of `prop:tangent`
(`03-tangent.tex`, lines 388–416) for one index and one real homomorphism. -/
def TangentPositive {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (y : Fin s → G.Point k) (q : Fin m → ℝ) : Prop :=
  ∀ Z : Fin s → Set G.sch.left,
    (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y l) ∈ Z l ∧ Z l ⊆ Y l) →
      TangentInjective Z (lieMatrix F hF q)

/-- **Product tangent obstruction**, §3, `lem:ax-product` (`03-tangent.tex`, lines 175–315), of
*The Abelian Zilber–Pink Conjecture* (24 September 2026), for rational points and factors in one
abelian variety `G` over an algebraically closed field `k ⊆ ℂ`.

Let `Z = ∏ Z l` be a product of irreducible closed subsets and `g` a complex linear map on
`Lie (G ^ s)` which is injective on the tangent space at no smooth point of `Z`, that is
`P_Z(g) = 0`. Then there are abelian subvarieties `C l` such that at every point `y` of `Z` the
local dimensions of the fibers `Z l ∩ (y l + C l)` add up to more than the rank of `g` on
`⨁ Lie (C l)`. The `C l` are given with endomorphisms `B l` whose images they are; these exist by
complete reducibility and are defined over `k` (lines 388–398). The local dimension at `y l` is the
dimension of a component `K l` of the fiber through `y l`.

Proof in the source: scale the factors so that the ranks on all abelian subvarieties are maximal,
apply the theorem of Ax (J. Ax, *Some topics in differential algebraic geometry I*, Amer. J. Math.
94 (1972); Habegger–Pila, *O-minimality and certain atypical intersections*, Theorem 5.3) to a
fiber of `g` near a very general point, and degenerate the resulting abelian subvariety to a
product along a one-parameter group of scalings. This needs further decomposition. -/
theorem exists_product_obstruction [IsAlgClosed k] {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℂ E] (Z : Fin s → Set G.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC G) →ₗ[ℂ] E)
    (hg : ¬ TangentInjective Z g) :
    ∃ (C : Fin s → Subvariety G) (B : Fin s → (G.Point k →+ G.Point k))
      (hB : ∀ l, Represented (B l)), (∀ l p, p ∈ (C l).points ↔ ∃ t, B l t = p) ∧
      ∀ y : Fin s → G.Point k, (∀ l, image (y l) ∈ Z l) →
        ∃ K : Fin s → Set G.sch.left,
          (∀ l, IsClosed (K l) ∧ IsIrreducible (K l) ∧ image (y l) ∈ K l ∧
            K l ⊆ Z l ∩ (shift (y l)).left ⁻¹' (C l).carrier) ∧
          (Module.finrank ℂ ((Submodule.pi Set.univ fun l =>
            LinearMap.range (lieMap (hB l))).map g) : WithBot ℕ∞) <
              ∑ l, topologicalKrullDim (K l) := by
  sorry

end

end SectionConjecture.Phase2.AllHigh
