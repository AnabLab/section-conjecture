import SectionConjecture.Standard.AbelMapUnramified.Diagonal
import SectionConjecture.Standard.AbelMapUnramified.Family
import SectionConjecture.Standard.AbelMapUnramified.Vanishing

/-!
# The Abel map of a curve of positive genus is unramified

The Abel map `t ↦ [t - q]` of a smooth projective curve of positive genus into its Picard scheme
is a closed immersion (J. S. Milne, *Jacobian varieties*, Proposition 2.3). Its injectivity on
points is `PicBaseChange.IsAbelMap.injective_comp`. Here we prove the infinitesimal half by testing
when a point over the dual numbers has the same Abel image as a constant point.
-/

namespace SectionConjecture

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open PicBaseChange AbelUnramified CategoryTheory
open scoped DualNumber

/-- **Standard result.** Let `X` be a smooth projective geometrically integral curve over a field
`k` with a rational point `q`, of positive genus `h¹(X, 𝒪_X) ≠ 0`, and let `D` represent `Pic⁰`
of `X`. Then the Abel map `φ : X → D`, `t ↦ [t - q]` (`IsAbelMap`), is formally unramified.

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
Springer, 1986, Proposition 2.3: for a complete nonsingular curve `C` of genus `g > 0` over a
field and a rational point `P`, the map `f^P : C → J`, `Q ↦ [Q - P]`, is a closed immersion, so
it is unramified. Its proof passes to an algebraically closed field and translates to `Q = P`.
There the differential `T_P(C) → T_0(J) = H¹(C, 𝒪_C)` (Proposition 2.1) is dual to the evaluation
`Γ(C, Ω¹) → T_P(C)^∨` (Proposition 2.2), which is onto because `Γ(C, Ω¹(-P))` has dimension
`g - 1` by Riemann–Roch. Equivalently, the differential at `P` is the coboundary map of
`0 → 𝒪_C → 𝒪_C(P) → 𝒪_C(P)|_P → 0`, which is injective because `h⁰(𝒪_C(P)) = 1` in positive
genus.

We use the equivalent argument with the linear system of a point. Every section of
`𝒪(P)` vanishes at `P`, since otherwise its ratio with the defining section would have
a single simple pole. This persists after flat base change to the dual numbers. If an
infinitesimal point has the same Abel image as the constant point, its graph therefore
contains the constant point as a subscheme. The two points coincide. -/
theorem Standard.formallyUnramified_of_isAbelMap {k : Type} [Field k] (X : SmoothProjCurve k)
    (hg : X.toSFT.X.𝒪.self.h X.toSFT.π 1 ≠ 0) {q : star k ⟶ X.toSFT} {D : AGp (Sp k)}
    {M : Lines X.toSFT (PicCore.over D.alg)} (r : RepresentsZero X.toSFT q D M)
    {φ : PicCore.over X.toSFT ⟶ PicCore.over D.alg} (hφ : IsAbelMap r φ) :
    FormallyUnramified φ.left := by
  have : LocallyOfFiniteType (φ.left ≫ D.alg.π) := by
    change LocallyOfFiniteType (φ.left ≫ (PicCore.over D.alg).hom)
    rw [Over.w]
    exact inferInstanceAs (LocallyOfFiniteType X.toSFT.π)
  have : LocallyOfFiniteType φ.left := locallyOfFiniteType_of_comp _ D.alg.π
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have hd (x : X.toSFT.X) : X.toSFT.π.rdim x = 1 := by
    exact_mod_cast (X.toOver.hom.rdim_eq_dim x).trans X.dim_eq_one
  obtain ⟨L, s, hs, -, hΔ⟩ := X.toSFT.π.cut_diagonal hd
  apply formallyUnramified_of_constant_lifts
  intro K _ x t ht
  let := (Sp.pre (x ≫ X.toSFT.π)).toAlgebra
  let i := (SAV.spec k K).hom
  have hi : x ≫ X.toSFT.π = i := (Sp.map_pre _).symm
  let Y := X.baseChangeModel K
  let c : SFT.Cart i Y.toSFT X.toSFT := X.toSFT.cart i
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let y : Over.mk i ⟶ PicCore.over X.toSFT := Over.homMk x hi
  let p := cartLift c y
  let d := fiberObj c (cartPoint c p)
  have hv : ∀ v : Y.toSFT.X.Raw, (d.lineMap L).Reg v → p.hom.rawMap v = 0 :=
    rawMap_eq_zero_of_hypersurface Y ((JacobianGenus.h_sftBaseChange X K).trans_ne hg)
      p _ _ (hs.pull d) (isHypersurface_slice c p s hΔ)
  let σ := algebraMap K K[ε]
  have hu : (Sp.map σ ≫ x) ≫ X.toSFT.π = Sp.map σ ≫ i := by rw [Category.assoc, hi]
  have ht' : t ≫ X.toSFT.π = Sp.map σ ≫ i := by
    have e : φ.left ≫ D.alg.π = X.toSFT.π := φ.w
    rw [← e, ← Category.assoc, ht, Category.assoc, Category.assoc, e, hi]
  let a : Over.mk (Sp.map σ ≫ i) ⟶ PicCore.over X.toSFT := Over.homMk t ht'
  let b : Over.mk (Sp.map σ ≫ i) ⟶ PicCore.over X.toSFT := Over.homMk (Sp.map σ ≫ x) hu
  have he : a ≫ φ = b ≫ φ := Over.OverMorphism.ext (ht.trans (Category.assoc _ _ _).symm)
  have hb : b.left = Sp.map σ ≫ p.hom ≫ c.hom :=
    congrArg (Sp.map σ ≫ ·) (congrArg CommaMorphism.left (cartPoint_cartLift c y)).symm
  exact eq_of_diagonal_class c p L s hs hΔ hv σ a b hb
    (specialize_diagonal_eq X r hφ L s hs hΔ a b he)

end SectionConjecture
