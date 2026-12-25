import SectionConjecture.Standard.ArtinSchreierGenus
import SectionConjecture.Standard.ArtinSchreierPRank
import SectionConjecture.Standard.WeilPairing
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Artin–Schreier curves: genus and `p`-rank

Standard result S4 of the plan for Lemma 4.1 (#716, #868; work item #872). Let `k` be an
algebraically closed field of characteristic `p`, and let `F/k` be the function field of the
Artin–Schreier curve `y^p − y = P(x)`, where `P ∈ k[X]` has degree `d` prime to `p`:
`F = k(x, y)` with `x` transcendental over `k`. Then

* `two_mul_genus_artinSchreier`: `F` has genus `(p − 1)(d − 1)/2`;
* `pRank_artinSchreier_eq_zero`: `F` has `p`-rank `0`, that is, `Pic⁰(F)[p] = 0`.

In §3 of the draft (`metrored.tex`), the components of the special fibre of `D_χ` over the zeros
of the special differential are Frobenius twists of such curves (step D3, #869). The genus is
TauCeti's `TauCeti.genus` and `Pic⁰(F)` is `WeilPairing.Pic0`.
-/

open scoped Polynomial

namespace SectionConjecture.Standard

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime]
  [CharP k p]

/-- **Standard result.** The genus of an Artin–Schreier curve. Let `k` be algebraically closed of
characteristic `p`, and `F = k(x, y)` with `x` transcendental over `k` and `y^p − y = P(x)` for a
polynomial `P ∈ k[X]` of degree `d` prime to `p`. Then `F` has genus `(p − 1)(d − 1)/2`.

H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254,
Springer, 2009, Proposition 3.7.8 (f), and Proposition 3.7.10 for this curve. The only pole of
`P(x)` on `k(x)` is at `x = ∞`, of order `d` prime to `p`. So `F/k(x)` is an Artin–Schreier
extension of degree `p`, totally ramified over `∞` and unramified elsewhere, and
`g = (p − 1)/2 · (−2 + (d + 1))`.

Searched Mathlib, TauCeti and openai/math. TauCeti has the genus of a function field
(`TauCeti.genus`) and Riemann–Roch, but nothing on Artin–Schreier extensions of function fields.
Mathlib and openai/math have no genus of function fields. -/
theorem two_mul_genus_artinSchreier (hF : TauCeti.IsFunctionField k F) {x y : F}
    (hx : Transcendental k x) (hgen : IntermediateField.adjoin k {x, y} = ⊤) {P : k[X]}
    (hP : ¬ p ∣ P.natDegree) (hxy : y ^ p - y = Polynomial.aeval x P) :
    2 * TauCeti.genus k F = (p - 1) * (P.natDegree - 1) :=
  ArtinSchreierGenus.two_mul_genus hF hx hgen hP hxy

/-- **Standard result.** An Artin–Schreier curve has `p`-rank `0`. Let `k` be algebraically closed
of characteristic `p`, and `F = k(x, y)` with `x` transcendental over `k` and `y^p − y = P(x)` for
a polynomial `P ∈ k[X]` of degree prime to `p`. Then `Pic⁰(F)` has no `p`-torsion.

This is the Deuring–Shafarevich formula `γ_Y − 1 = |G| (γ_X − 1) + Σ_y (e_y − 1)` for a Galois
cover `Y → X` of curves whose group `G` is a `p`-group, where `γ` is the `p`-rank. Here
`Y → ℙ¹` has group `ℤ/p` and is totally ramified at one point only, so `γ_Y − 1 = −p + (p − 1)`.
R. M. Crew, *Etale p-covers in characteristic p*, Compositio Math. 52 (1984), 31–45,
Corollary 1.8; R. C. Subrao, *The p-rank of Artin–Schreier curves*, Manuscripta Math. 16 (1975),
169–193.

Searched Mathlib, TauCeti and openai/math: none of them has the `p`-rank of a curve or the
Deuring–Shafarevich formula. -/
theorem pRank_artinSchreier_eq_zero (hF : TauCeti.IsFunctionField k F) {x y : F}
    (hx : Transcendental k x) (hgen : IntermediateField.adjoin k {x, y} = ⊤) {P : k[X]}
    (hP : ¬ p ∣ P.natDegree) (hxy : y ^ p - y = Polynomial.aeval x P)
    (c : WeilPairing.Pic0 hF) (hc : p • c = 0) : c = 0 :=
  ArtinSchreierPRank.eq_zero_of_nsmul_eq_zero hF hx hgen hP hxy c hc

end SectionConjecture.Standard
