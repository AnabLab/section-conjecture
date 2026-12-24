import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic

/-!
# Galois cohomology of finite modules over `p`-adic fields

Tate's theorems on the cohomology of finite Galois modules over a finite extension `k` of `ℚ_p`:
finiteness, vanishing above degree two, and the local Euler characteristic formula. The draft
uses them in §5 for the local groups `Π_v` (`sec:metrotower`, splitglobal.tex l.289–295, the
finiteness and dimension hypotheses of Lemma 5.2 `lem:approx` and the local duality in the proof
of Lemma 5.3 `lem:kcost`), citing Neukirch–Schmidt–Wingberg `[nsw]`.

A finite discrete `G_k`-module is a `TopRep ℤ G_k` whose underlying group is finite and discrete,
with a jointly continuous action. Cohomology is Mathlib's `continuousCohomology`.

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies. TauCeti
(`NumberTheory/ClassFieldTheory/FiniteCohomology.lean`) proves finiteness of `H⁰` and `H¹` for
finite modules over nonarchimedean local fields, and the dimension of `H¹(G_k, 𝔽_p)`; it does
not build against our Mathlib. No dependency has finiteness of `H²`, the cohomological
dimension or the Euler characteristic formula.
-/

namespace SectionConjecture.Standard

open CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k]

/-- A finite discrete `G_k`-module: finite, discrete, with a jointly continuous action. -/
structure IsFiniteDiscrete (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k)) : Prop where
  finite : Finite M
  discrete : DiscreteTopology M
  continuous_action : Continuous fun x : Field.absoluteGaloisGroup k × M ↦ M.ρ x.1 x.2

include p in
/-- **Standard result.** The continuous cohomology of a finite discrete Galois module over a
finite extension `k` of `ℚ_p` is finite in every degree. J.-P. Serre, *Galois Cohomology*,
Springer, 1997, Chapter II, §5.2; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Chapter VII, §1. -/
theorem finite_continuousCohomology_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) (n : ℕ) :
    Finite (continuousCohomology n M) := by
  sorry

include p in
/-- **Standard result.** The absolute Galois group of a finite extension `k` of `ℚ_p` has
cohomological dimension `2`: the cohomology of a finite discrete module vanishes in degrees
`≥ 3`. J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter II, §5.3;
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Chapter VII, §1. -/
theorem subsingleton_continuousCohomology_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  sorry

/-- **Standard result.** Tate's local Euler characteristic formula: for a finite discrete
Galois module `M` over a finite extension `k` of `ℚ_p`,
`#H⁰(k, M) · #H²(k, M) / #H¹(k, M) = p^{-[k:ℚ_p] v_p(#M)}`. J.-P. Serre, *Galois Cohomology*,
Springer, 1997, Chapter II, §5.7, Theorem 5; J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Theorem 7.3.1. -/
theorem card_continuousCohomology_one_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) :
    Nat.card (continuousCohomology 1 M) =
      Nat.card (continuousCohomology 0 M) * Nat.card (continuousCohomology 2 M) *
        p ^ (Module.finrank ℚ_[p] k * padicValNat p (Nat.card M)) := by
  sorry

end SectionConjecture.Standard
