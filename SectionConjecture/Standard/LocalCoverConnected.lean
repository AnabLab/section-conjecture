import SectionConjecture.Standard.DivisionSaturation
import SectionConjecture.Standard.DivisionFiber
import SectionConjecture.Standard.PointedComponent

/-!
# Pullbacks of multiplication by `N` along an Albanese map of a curve are connected

Draft §2, `intnorms.tex` l.13–16. We prove connectedness directly over the base field,
using the universal property of the Albanese map.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

-- Keep the category instance used in the original statement when importing the descent API.
attribute [local instance high] CategoryStruct.toQuiver

/-- Let `X` be a smooth projective geometrically integral curve over a field
`k` of characteristic zero, `x₀ ∈ X(k)`, and `a : X → A` an Albanese morphism for `(X, x₀)` (so
`A` is the Jacobian of `X` and `a` the Abel map at `x₀`). Then for every `N ≥ 1` the fibre product
`X ×_{A,[N]} A` of `a` and multiplication by `N` is geometrically connected over `k`.

The component through the zero lift of `x₀` is geometrically connected and maps onto `X`.
Its fiber over `x₀` is a subgroup of `A[N]` that acts by translations on this component.
The quotient map by this subgroup factors through multiplication by `N` by the Albanese
property, so the component contains whole fibers of the division cover. -/
theorem geometricallyConnected_pullback_mulBy {k : Type} [Field k] [CharZero k]
    (X : SmoothProjCurve k) (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X.toOver) (A : AbelianVariety k)
    (a : X.toOver ⟶ A.toOver) (ha : AbelianVariety.IsAlbanese x₀ a) {N : ℕ} (hN : 0 < N) :
    GeometricallyConnected
      (pullback a (AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy A N))).hom := by
  let m := AbelianVariety.Hom.toOverHom (AbelianVariety.mulBy A N)
  let C := pullback a m
  let c : C ⟶ X.toOver := pullback.fst a m
  let d : C ⟶ A.toOver := pullback.snd a m
  have hc : IsPullback c d a m := IsPullback.of_hasPullback a m
  let y : 𝟙_ (Over (Spec (.of k))) ⟶ C :=
    pullback.lift x₀ (1 : 𝟙_ _ ⟶ A.toOver) (by rw [ha.comp_eq_one, MonObj.one_comp]; rfl)
  obtain ⟨hf, het, hp, hr⟩ := divisionPullback_properties hc hN
  obtain ⟨O, -, hclosed, hgeom, q, hq⟩ :=
    exists_geometricallyConnected_component C y.left y.w
  let U := Over.mk (O.ι ≫ C.hom)
  let e : U ⟶ C := Over.homMk O.ι rfl
  let x : 𝟙_ (Over (Spec (.of k))) ⟶ U := Over.homMk q (by
    change q ≫ O.ι ≫ C.hom = _
    rw [← Category.assoc, hq, y.w])
  have hxe : x ≫ e = y := Over.OverMorphism.ext hq
  have hx : x ≫ e ≫ c = x₀ := by rw [← Category.assoc, hxe]; exact pullback.lift_fst _ _ _
  have hu : x ≫ e ≫ d = 1 := by rw [← Category.assoc, hxe]; exact pullback.lift_snd _ _ _
  have : IsOpenImmersion e.left := inferInstanceAs (IsOpenImmersion O.ι)
  have he : IsClosed (Set.range e.left) := by
    change IsClosed (Set.range O.ι)
    rwa [Scheme.Opens.range_ι]
  have : GeometricallyConnected U.hom := hgeom
  obtain ⟨hf', het', hs⟩ := clopen_divisionPullback_properties (c := c) e he x
  obtain ⟨hfH, hetH, hi, hm⟩ := clopen_divisionFiber_properties hc e x₀
  apply geometricallyConnected_of_saturated_open e c
  intro V r s h
  exact exists_lift_division_of_isAlbanese ha hc e he x hx hu hi r s h

end SectionConjecture.Standard
