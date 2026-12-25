import SectionConjecture.PartI.SplitNear.FormalDivision
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.Foundations.CpExtensions

/-!
# Division by `p` on the formal group of an abelian scheme

Let `𝒜` be an abelian scheme over the integers `O_E` of a finite extension `E` of a `p`-adic
field inside `ℂ_p`. The points of `𝒜(O_{ℂ_p})` that are `0` modulo `p^m` are the points of the
formal group `F̂` of `𝒜` along its zero section with coordinates in `(p^m O_{ℂ_p})^g`. For `p` odd
and `m ≥ 1` the formal logarithm is an isomorphism `F̂(p^m O_{ℂ_p}) ≅ (p^m O_{ℂ_p})^g`, under which
`[p]` is multiplication by `p`. So `[p]` maps the points that are `0` modulo `p^m` onto those that
are `0` modulo `p^{m+1}`.

The proof uses successive approximation. At each step we divide the coordinate
increments at the origin and use smoothness to lift them. A third finite difference
computes the multiple to one extra digit for odd `p`. Completeness then gives the
required point.

Searched Mathlib, TauCeti and openai/math (`OAI/RingTheory/FormalGroup/`,
`OAI/Algebra/FormalGroup/`): they have formal group laws and their logarithms over rings, but not
the formal group of an abelian scheme, nor its comparison with the points of the scheme. The
inclusion half (`[p]` maps the `p^m`-ball into the `p^{m+1}`-ball) is
`LocalCover.reductionMod_nsmul_p_eq_zero` in `PartI/BoundedDifferent.lean`.
-/

namespace SectionConjecture.Standard

open CpExt LocalCover

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Standard result.** Let `p` be odd, `E/k` finite inside `ℂ_p` and `𝒜` an abelian scheme over
`O_E` with generic fibre `A`. For `m ≥ 1`, every point of `A(ℂ_p)` that is `0` modulo `p^{m+1}`
is `p y` for a point `y` that is `0` modulo `p^m`.

The points that are `0` modulo `p^m` form `F̂(p^m O_{ℂ_p})`, for the `g`-dimensional formal group
`F̂` of `𝒜` along its zero section. Its logarithm has the form `Σ_j a_j X^j` with `j a_j`
integral, so for `v(p) = 1 < m (p − 1)` it maps `F̂(p^m O_{ℂ_p})` isomorphically onto
`(p^m O_{ℂ_p})^g`, and `[p]` becomes multiplication by `p`. Source: J. H. Silverman, *The
Arithmetic of Elliptic Curves*, 2nd ed., Chapter IV, Proposition 3.2 and Theorem 6.4(b), stated
for one variable over a complete discrete valuation ring; the proofs are the same in `g`
variables and over `O_{ℂ_p}`. Draft §4, `splitlocal.tex` l.264–268. -/
theorem exists_nsmul_p_eq_of_reductionMod_eq_zero (hp : p ≠ 2) (E : IntermediateField k ℂ_[p])
    (hE : FiniteDimensional k E) {A : SAV.AbVar E} (𝒜 : A.GoodModel (intSubring p E)) {m : ℕ}
    (hm : 1 ≤ m) {x : A.Point ℂ_[p]}
    (hx : 𝒜.reductionMod (W := PadicComplexInt p) rfl
      (Ideal.span {(p : PadicComplexInt p) ^ (m + 1)}) x = 0) :
    ∃ y : A.Point ℂ_[p], 𝒜.reductionMod (W := PadicComplexInt p) rfl
        (Ideal.span {(p : PadicComplexInt p) ^ m}) y = 0 ∧ p • y = x := by
  let red (n : ℕ) := 𝒜.reductionMod (W := PadicComplexInt p) rfl
    (Ideal.span {(p : PadicComplexInt p) ^ n})
  exact exists_division_of_step red p
    (fun {_ _} h {_ _} hxy => reductionMod_pow_eq_of_le p 𝒜 h hxy)
    (fun {_} h => eq_zero_of_forall_reductionMod_eq_zero p 𝒜 h)
    (exists_approx_division_padicComplex p hp 𝒜)
    (exists_limit_padicComplex p 𝒜) hm hx

end SectionConjecture.Standard
