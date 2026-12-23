import Mathlib.AlgebraicGeometry.OrderOfVanishing
import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# The Jacobian of a pointed curve

Draft Cor 9.4 (`cor:full`), last sentence, uses the Abel morphism and
its interpretation on divisor classes.
-/

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {K : Type} [Field K] (X : SmoothProjCurve K)

/-- The prime divisors of a smooth proper curve are its closed points. -/
abbrev PrimeDivisor := {x : X.toOver.left // Order.coheight x = 1}

/-- Divisors of degree zero, weighted by the degrees of the residue fields. -/
noncomputable abbrev DivisorsZero :=
  WeilDivisor.weightedDegreeZeroSubgroup
    (fun x : X.PrimeDivisor => (X.toOver.hom.residueDegree x.val : ℤ))

/-- On a smooth proper geometrically integral curve over a field of characteristic
zero with a rational base point, the Abel morphism sends a rational point to
the class of its difference with the base point. The degree-zero divisor
classes over the ground field give all rational points of the Jacobian.

J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (1986),
Theorems 1.1 and 1.2 and the construction of the map in §2 immediately
after Proposition 2.1. Here the class map is given by its surjectivity
and kernel, and the two prime divisors are specified by their supports.

This is not an input: it follows from the Picard scheme in openai/math. Below, `BSD` is
`OAI.AlgebraicGeometry.FunctionFieldBSD`; its Picard schemes are over any field. A route:
* `BSD.PicCore.Picard.exists_rep`, with the instance `BSD.PicCore.Picard.functionBSD`
  from `BSD.Assembly.BirchSwinnertonDyer`, represents `Pic⁰` of a smooth projective
  geometrically connected scheme with a rational point. The curve is projective by
  `OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.projective`.
* In characteristic zero the representing group is an abelian variety. `asAbVar` in
  `SectionConjecture.LogBound.Projection.Spread` converts it to `SAV.AbVar`.
* Its rational points are the line bundles of degree zero, by `onPt`, `inj_onPt` and
  `range_iff_degree` in `BSD.PicardSchemes.Degree`. `BSD.WeilDivisors` relates them to
  divisors (`toPic_surjective`, `toPic_divisor`, `degree_toPic`). This gives `cl`.
* The Abel morphism comes from the universal property, applied to the normalized class
  of the diagonal minus `q × X`; see `cut_diagonal` and `cut_section` in
  `BSD.IntersectionTheory.Marked`. -/
theorem exists_jacobian [CharZero K] [IsIntegral X.toOver.left] [IsLocallyNoetherian X.toOver.left]
    (q : SAV.spec K K ⟶ X.toOver) :
    ∃ (J : SAV.AbVar K) (φ : X.toOver ⟶ J.sch) (cl : X.DivisorsZero →+ J.Point K),
      Function.Surjective cl ∧
      (∀ D, cl D = 0 ↔ ∃ f : X.toOver.left.functionFieldˣ,
        ∀ x : X.PrimeDivisor, D.val x = X.toOver.left.ord f.val x.val) ∧
      ∀ (p : SAV.spec K K ⟶ X.toOver) (a b : X.PrimeDivisor),
        a.val = p.left (⊥ : PrimeSpectrum K) → b.val = q.left (⊥ : PrimeSpectrum K) →
        ∀ D : X.DivisorsZero, D.val = WeilDivisor.ofPoint a - WeilDivisor.ofPoint b →
          Additive.ofMul (p ≫ φ) = cl D := by
  sorry

end SectionConjecture.SmoothProjCurve
