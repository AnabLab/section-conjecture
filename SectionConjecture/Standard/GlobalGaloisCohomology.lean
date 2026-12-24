import SectionConjecture.PartI.HermiteMinkowski
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Galois cohomology of finite modules over `G_{K,S}`

Finiteness, cohomological dimension and the Euler characteristic formula for the Galois group
`G_{K,S}` of the maximal extension of
a number field `K` unramified outside the places above a set `S` of rational primes
(`PartI.GalS`; the archimedean places are always allowed to ramify). The draft uses them in §5
(`sec:metrotower`): for the classes `eq:metroclasses` (splitglobal.tex l.163–171, "the only
possible outgoing target in degree three of `G_{K,S}` vanishes for odd `p` by cohomological
dimension and finiteness") and for the hypotheses of Lemma 5.2 `lem:approx` (l.289–295), citing
Neukirch–Schmidt–Wingberg `[nsw]`. These are items B9 (#591) and #622 of #557.

A finite discrete module is a `TopRep ℤ G` whose underlying group is finite and discrete, with a
jointly continuous action (`IsFiniteDiscreteRep`). For `G = G_k` with `k` a `p`-adic field this is
`IsFiniteDiscrete`. Cohomology is Mathlib's `continuousCohomology`. That every prime dividing
`#M` lies in `S` says that `#M` is a unit in the ring of `S`-integers.

Local Tate duality and global reciprocity for cup products, the rest of item B9, need cup
products and localization maps for continuous cohomology (item A10). They are not stated here.

Searched Mathlib, TauCeti, openai/math, ClassFieldTheory and the other pinned dependencies for
restricted ramification, `G_S` and Poitou–Tate duality. TauCeti has finiteness and
cohomological dimension results for pro-`p` groups (`Topology/Algebra/Group/Profinite/ProP/`),
and nothing for `G_{K,S}`. No dependency has the finiteness of `H²(G_{K,S}, M)` or Poitou–Tate
duality.
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI

/-- A finite discrete module over a topological group `G`: finite, discrete, with a jointly
continuous action. -/
structure IsFiniteDiscreteRep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : TopRep.{0} ℤ G) : Prop where
  finite : Finite M
  discrete : DiscreteTopology M
  continuous_action : Continuous fun x : G × M ↦ M.ρ x.1 x.2

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- **Standard result.** Let `K` be a number field and `S` a finite set of rational primes. If
`M` is a finite discrete `G_{K,S}`-module whose order is divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` is finite for every `n`. J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., BookSurge, 2006, Chapter I, Corollary 4.15 (p. 62), for the set of places of `K` above
`S` and the archimedean places. -/
theorem finite_continuousCohomology_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  sorry

/-- **Standard result.** Let `K` be a number field and `S` a set of rational primes. If `M` is a
finite discrete `G_{K,S}`-module of odd order divisible only by primes in `S`, then
`H^n(G_{K,S}, M)` vanishes for `n ≥ 3`. So `cd_p G_{K,S} ≤ 2` for odd `p ∈ S`. J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 4.10 (c) (p. 57):
for `n ≥ 3`, restriction is a bijection from `H^n(G_{K,S}, M)` onto the product of the groups
`H^n(K_v, M)` over the real places `v`. Each of these is the cohomology of a group of order `2`
in positive degree, so it is killed by `2` and by the odd order of `M`. -/
theorem subsingleton_continuousCohomology_galS (S : Set ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hodd : Odd (Nat.card M)) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  sorry

/-- **Standard result.** Tate's global Euler characteristic formula. Let `K` be a number field,
`S` a finite set of rational primes and `M` a finite discrete `G_{K,S}`-module whose order is
divisible only by primes in `S`. For each infinite place `v` let `c v` generate the decomposition
group: complex conjugation for an embedding `Kb → ℂ` extending `v` if `v` is real, and `1` if
`v` is complex. Then
`#H¹(G_{K,S}, M) · ∏_{v | ∞} #M^{c v} = #H⁰(G_{K,S}, M) · #H²(G_{K,S}, M) · (#M)^{[K:ℚ]}`.
J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 5.1
(p. 67): `#H⁰ · #H² / #H¹ = ∏_{v arch} #H⁰(G_v, M) / |#M|_v`, where the normalized absolute
values give `∏_{v arch} |#M|_v = (#M)^{[K:ℚ]}`. -/
theorem card_continuousCohomology_one_galS (S : Finset ℕ) (M : TopRep.{0} ℤ (GalS K Kb S))
    (hM : IsFiniteDiscreteRep M) (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (c : NumberField.InfinitePlace K → Gal(Kb/K))
    (hc : ∀ v, (v.IsReal → ∃ ψ : Kb →+* ℂ, ψ.comp (algebraMap K Kb) = v.embedding ∧
      ∀ x, ψ (c v x) = starRingEnd ℂ (ψ x)) ∧ (v.IsComplex → c v = 1)) :
    Nat.card (continuousCohomology 1 M) *
        ∏ v, Nat.card {m : M // M.ρ (c v : GalS K Kb S) m = m} =
      Nat.card (continuousCohomology 0 M) * Nat.card (continuousCohomology 2 M) *
        Nat.card M ^ Module.finrank ℚ K := by
  sorry

end SectionConjecture.Standard
