import SectionConjecture.LogBound.Extension.Models

/-!
# Descent of an abelian variety to a countable subfield

An abelian variety over a field `F` is of finite presentation over `F`, so it is defined, with
its group law, over a finitely generated, hence countable, subfield `k ⊆ F` (EGA IV₃ §8). Item A6
of the Theorem 5.1 work list (#557) uses this to count torsion points by comparison with `ℂ`
(`Standard/TateRank.lean`). The base change is stated in openai/math's language of algebraic
groups: a cartesian square `AGp.Cart` from the model of `A` to the model of `B`, compatible with
addition.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (model)

/-- **Standard result.** An abelian variety `A` over a field `F` is the base change of an
abelian variety `B` over a countable subfield `k ⊆ F`: the scheme `A` and its group law are given
by finitely many equations, so they are defined over a finitely generated subfield `k`, and
properness and geometric integrality descend to `B`. A. Grothendieck, *EGA IV₃*, Publ. Math.
IHÉS 28 (1966), Théorème 8.8.2 (models of schemes and morphisms of finite presentation),
Théorème 8.10.5 (xii) (properness) and *EGA IV₃* Théorème 9.7.7 (geometric integrality); see also
J. S. Milne, *Abelian Varieties* (in *Arithmetic Geometry*, Springer, 1986), Remark 8.4.

Searched Mathlib, TauCeti and openai/math. Mathlib's `AffineTransitionLimit` and `SpreadingOut`
descend morphisms and properties to a stage of a limit, but not schemes of finite presentation.
openai/math's `CountableProjectiveAbelianModel` (not built here) descends projectively presented
`AbelianModuli` abelian schemes over algebraically closed fields only. -/
theorem exists_countable_descent {F : Type} [Field F] (A : SAV.AbVar F) :
    ∃ (k : Subfield F) (_ : Countable k) (B : SAV.AbVar k),
      Nonempty (AGp.Cart (Sp.map k.subtype) (model A) (model B)) := by
  sorry

end SectionConjecture.Standard
