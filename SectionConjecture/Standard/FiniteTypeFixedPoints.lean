import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Points of a scheme of finite type fixed by a field endomorphism

Let `X` be a quasi-compact scheme locally of finite type over a ring `R`, and `κ` a field over
`R`. An endomorphism `τ` of `κ` over `R` acts on the `κ`-points of `X`. If its fixed field is
finite, only finitely many `κ`-points are fixed. Used for Lemma 4.2 (`lem:splitcount`, draft §4,
`splitlocal.tex` l.297–300): "the residual abelian variety has only finitely many points over the
corresponding finite field".
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.Standard

/-- **Standard result.** Let `X` be a quasi-compact scheme locally of finite type over `R`, and let
`τ` be an endomorphism of a field `κ` over `R` (`τ ∘ g = g`) whose fixed points form a finite set
`F`. Then only finitely many `κ`-points of `X` over `R` are fixed by `τ`.

`X` has a finite cover by affine opens `Spec A_i` with `A_i` finitely generated over `R`. A
`κ`-point lies in one of them and is given by an `R`-algebra map `A_i → κ`. If it is fixed by `τ`,
this map takes values in `F`, and it is determined by the images of finitely many generators of
`A_i`. In other words the fixed points are the points over the finite field `F`, and a scheme of
finite type over a finite field has finitely many rational points (A. Grothendieck,
J. Dieudonné, *EGA I*, Springer 1971, §6.4–6.5; R. Hartshorne, *Algebraic Geometry*, Springer
1977, Ch. II, Exercise 3.3 for the reduction to affine pieces).

Searched Mathlib, TauCeti, openai/math and this project for the finiteness of the points of a
scheme of finite type over a finite field. This project has the finiteness of the lifts along a
locally quasi-finite morphism (`Standard.finite_lifts_of_locallyQuasiFinite`), which does not
apply to `X → Spec R`. -/
theorem finite_fixed_specOver {R : Type} [CommRing R] (X : Over (Spec (.of R)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] {κ : Type} [Field κ] (g : R →+* κ)
    (τ : κ →+* κ) (hτ : τ.comp g = g) (hfin : {y : κ | τ y = y}.Finite) :
    {x : specOver g ⟶ X | specOverMap τ hτ ≫ x = x}.Finite := by
  sorry

/-- The `κ`-points of a good model fixed by an endomorphism `τ` of `κ` over `O` form a finite set
when the fixed field of `τ` is finite (`finite_fixed_specOver`). -/
theorem _root_.SAV.AbVar.GoodModel.finite_fixed_pointOf {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} (𝒜 : A.GoodModel O) {κ : Type} [Field κ] (g : O →+* κ)
    (τ : κ →+* κ) (hτ : τ.comp g = g) (hfin : {y : κ | τ y = y}.Finite) :
    {x : 𝒜.PointOf g | 𝒜.pointMap τ hτ x = x}.Finite := by
  refine ((finite_fixed_specOver 𝒜.sch g τ hτ hfin).image Additive.ofMul).subset ?_
  intro x hx
  exact ⟨Additive.toMul x, congrArg Additive.toMul hx, rfl⟩

end SectionConjecture.Standard
