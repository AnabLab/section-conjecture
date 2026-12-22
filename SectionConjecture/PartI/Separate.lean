import Mathlib.Tactic.Linarith

/-!
# Draft Lemma 7.1 (`lem:separate`): the Riemann–Hurwitz step

The proof of draft Lemma 7.1 ends as follows. The image curve has a
normalization `C` of genus at least `dim A = g`. Since `g ≥ 2`,
Riemann–Hurwitz forces both maps `X^{(i)} → C` and `X^{(j)} → C` to have
degree one.

This file formalizes that step in its numerical form. Let `f : X → Y` be a
finite morphism of smooth projective curves over an algebraically closed
field of characteristic `0`, of degree `d`. Riemann–Hurwitz reads
`2 g_X - 2 = d (2 g_Y - 2) + deg R`, where `R` is the ramification divisor and
`deg R ≥ 0`. If `g_X ≤ g_Y` and `g_Y ≥ 2`, then `d ≤ 1`, so `d = 1`.

## Relation with Tau Ceti

Tau Ceti proves Riemann–Hurwitz for function fields, as
`TauCeti.hurwitz_genus_formula_geometricDegree`
(`TauCeti/FieldTheory/FunctionField/Different/Hurwitz.lean`). For a curve map
`f : X → Y` one takes the following inputs.
* The base field is `F = k(Y)` and the extension is `F' = k(X)`. Take `k' = k`.
* `d` is `geometricDegree F k F'`. This equals `Module.finrank F F'` by
  `TauCeti.geometricDegree_eq_finrank`.
* `R` is `Divisor.degree (Divisor.different k F' hF)`. Its nonnegativity is
  `TauCeti.Divisor.zero_le_degree_different`.
* The constant-field hypotheses `IsIntegrallyClosedIn k F` and
  `IsIntegrallyClosedIn k F'` hold because `k` is algebraically closed.
  Separability of `F'/F` holds because the characteristic is `0`.
Tau Ceti also identifies the scheme genus with the function-field genus, as
`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.genus_eq_genus_functionField`.

That instantiation is not compiled here. The Tau Ceti checkout under
`.lake/packages` targets Lean `v4.35.0-rc3` and a newer Mathlib than this
project (Lean `v4.34.1`). Its function-field modules, including the genus and
the Hurwitz formula, do not build against this project's Mathlib. Also,
neither Mathlib nor Tau Ceti provides the extension of function fields
induced by a dominant morphism of curves, or the identification of the degree
of a finite morphism with the degree of that extension.
-/

namespace SectionConjecture.PartI

/-- **Arithmetic core of the Riemann–Hurwitz step in Lemma 7.1.**
Suppose `2 g_X - 2 = d (2 g_Y - 2) + R` with `R ≥ 0`, `g_Y ≥ 2` and
`g_X ≤ g_Y`. Then `d ≤ 1`.

For a finite morphism `X → Y` of smooth projective curves, `d` is its degree
and `R` is the degree of the ramification divisor, which is the different in
`TauCeti.hurwitz_genus_formula_geometricDegree`. -/
theorem le_one_of_hurwitz {gX gY d : ℕ} {R : ℤ}
    (hH : 2 * (gX : ℤ) - 2 = d * (2 * gY - 2) + R) (hR : 0 ≤ R)
    (hgY : 2 ≤ gY) (hle : gX ≤ gY) : d ≤ 1 := by
  by_contra hd
  have hd' : (2 : ℤ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  have hgY' : (2 : ℤ) ≤ gY := by exact_mod_cast hgY
  have hle' : (gX : ℤ) ≤ gY := by exact_mod_cast hle
  nlinarith

/-- **The Riemann–Hurwitz step in draft Lemma 7.1, numerically.**
Let `X → Y` be a finite morphism of curves of degree `d ≥ 1` such that
`2 g_X - 2 = d (2 g_Y - 2) + R` with `R ≥ 0`. If `g_X = g ≥ 2` and
`g_Y ≥ g`, then `d = 1`.

In the draft, `X` is one of `X^{(i)}`, `X^{(j)}` and `Y` is the normalization
of their common image curve in `A`. That normalization has genus at least
`dim A = g`. -/
theorem eq_one_of_hurwitz {gX gY d : ℕ} {R : ℤ}
    (hH : 2 * (gX : ℤ) - 2 = d * (2 * gY - 2) + R) (hR : 0 ≤ R)
    (hd : 0 < d) (hg : 2 ≤ gX) (hle : gX ≤ gY) : d = 1 :=
  le_antisymm (le_one_of_hurwitz hH hR (hg.trans hle) hle) hd

end SectionConjecture.PartI
