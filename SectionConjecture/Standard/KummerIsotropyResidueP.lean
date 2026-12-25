import SectionConjecture.Standard.TateDuality

/-!
# Isotropy of the Kummer image in residue characteristic `p`

The case `ℓ = p` of `exists_nsmul_cup_kummer_kummer_eq_zero` (`Standard/PoitouTate.lean`), where
`ℓ` is the residue characteristic of the local field `L`. For `ℓ ≠ p` the Kummer classes are
torsion already, since `H¹(G_L, T_pA)` is finite there (`finite_tateRep_H1_of_natCast_ne_zero`).
For `ℓ = p` they are not, and the proof goes through the Bloch–Kato subspace `H¹_f`.
-/

open TauCeti SAV CategoryTheory

namespace SectionConjecture.Standard

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  {p : ℕ} [Fact p.Prime]

open scoped ValuativeRel in
/-- **Standard result.** The local Kummer image is isotropic up to torsion in residue
characteristic `p`. Let `A` be an abelian variety over `k`, and `L ⊇ k` a nonarchimedean local
field of characteristic zero whose residue characteristic is `p`, a finite extension of `ℚ_p`.
For every Galois-equivariant pairing `e : T_pA × T_pA → ℤ_p(1)` and all `P, Q ∈ A(L)`, the cup
product `e_*(κ(P) ⌣ κ(Q)) ∈ H²(G_L, ℤ_p(1))` of the Kummer classes is torsion.

Write `V = T_pA ⊗ ℚ_p`. Then `H²(G_L, ℤ_p(1)) ⊗ ℚ_p = H²(G_L, ℚ_p(1))` (J. Tate, *Relations
between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2), so it is enough that
the cup product vanishes in `H²(G_L, ℚ_p(1))`.
* The Kummer image of `A(L)` spans `H¹_f(G_L, V)` (S. Bloch and K. Kato, *L-functions and
  Tamagawa numbers of motives*, The Grothendieck Festschrift I, Progr. Math. 86 (1990), Example
  3.11).
* The pairing `e` is a `G_L`-map `V → V^*(1)`, which carries `H¹_f(G_L, V)` into
  `H¹_f(G_L, V^*(1))`, as `H¹_f` is functorial in `G_L`-maps (it is defined by `B_cris`).
* The cup product `H¹_f(G_L, V) × H¹_f(G_L, V^*(1)) → H²(G_L, ℚ_p(1))` vanishes (Bloch–Kato,
  Proposition 3.8).

Searched Mathlib, TauCeti and openai/math (`H¹_f`, Bloch–Kato, `B_cris`, `PadicTateTwist`, local
Tate duality): none has `H¹_f`, `B_cris`, local Tate duality or the local cohomology of abelian
varieties. This needs further decomposition. -/
theorem exists_nsmul_cup_kummer_kummer_eq_zero_of_natCast_eq_zero
    (hp : ((p : ℕ) : 𝓀[L]) = 0)
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p)) (P Q : A.Point L) :
    ∃ m : ℕ, m ≠ 0 ∧ m • e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

end SectionConjecture.Standard
