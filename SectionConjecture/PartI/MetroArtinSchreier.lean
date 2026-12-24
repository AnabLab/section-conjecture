import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.CharP.Defs

/-!
# The residue polynomial of the Artin–Schreier valuations is irreducible (§3, D3.7)

In the Gauss point of a disk at the level `j` (draft §3, `metrodisks.tex` l.145–180), the residue
field is `κ(S)` with `S` transcendental over `κ = 𝔽̄_p`, and the reduction of the Kummer equation is
`e (V^p − V)^{p^{j−1}} = P(S)` with `1 ≤ deg P < p` (eq:asredmetro). This file states that this
polynomial in `V` is irreducible over `κ(S)`, which gives the residue degree `p^j` used by
`exists_artinSchreier_extensions` and `adjoin_eq_top_of_topLevel` (`MetroResidueDisk.lean`).
-/

open Polynomial

namespace SectionConjecture

/-- **The twisted Artin–Schreier polynomial is irreducible** (draft §3, `metrodisks.tex`
l.174–178). Let `k` be a field of characteristic `p`, and `K = k(t)` with `t` transcendental over
`k`. For `e ∈ k` nonzero, `P ∈ k[X]` with `1 ≤ deg P < p` and `m ≥ 0`, the polynomial
`e (X^p − X)^{p^m} − P(t)` is irreducible over `K`.

Proof in the draft: put `Z = X^{p^m}`, so the polynomial is `e (Z^p − Z) − P(t)`. This is an
Artin–Schreier polynomial over `k(t)` (Lang, *Algebra*, VI Thm. 6.4): it is irreducible because
`P(t)/e` is not of the form `b^p − b` with `b ∈ k(t)`, the pole at infinity having order
`deg P`, prime to `p` (Stichtenoth, *Algebraic Function Fields and Codes*, Prop. 3.7.8). Over
`L = k(t)(z)`, `z` a root, `X^{p^m} − z` is irreducible because `z` is not a `p`-th power in `L`
(Lang, *Algebra*, VI Thm. 9.1): extending `d/dt` to the separable extension `L`,
`dz = −P'(t)/e ≠ 0`, since `P' ≠ 0` for `1 ≤ deg P < p`. So a root has degree `p · p^m` over `K`.
Mathlib has `X_pow_sub_C_irreducible_of_prime_pow_of_ne_two` for the second step when `p ≠ 2`,
and no Artin–Schreier irreducibility. Needs further decomposition. -/
theorem irreducible_artinSchreier_twist {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] {t : K} (htr : Transcendental k t)
    (hgen : IntermediateField.adjoin k {t} = ⊤) {e : k} (he : e ≠ 0) (P : k[X])
    (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) (m : ℕ) :
    Irreducible (C (algebraMap k K e) * (X ^ p - X) ^ (p ^ m) - C (aeval t P)) := by
  sorry

end SectionConjecture
