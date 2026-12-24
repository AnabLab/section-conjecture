import SectionConjecture.Standard.LocalDimension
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

For the dimension bound we use Tate's theorem for finite Galois extensions,
the local Brauer group calculation, Kummer theory and the Sylow criterion.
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

attribute [local instance] TopRep.distribMulAction in
include p in
/-- **Standard result.** The absolute Galois group of a finite extension `k` of `ℚ_p` has
cohomological dimension `2`: the cohomology of a finite discrete module vanishes in degrees
`≥ 3`. J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter II, §5.3;
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Chapter VII, §1. -/
theorem subsingleton_continuousCohomology_padic (M : TopRep.{0} ℤ (Field.absoluteGaloisGroup k))
    (hM : IsFiniteDiscrete k M) {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (continuousCohomology n M) := by
  let : Finite M.V := hM.finite
  let : DiscreteTopology M.V := hM.discrete
  let : ContinuousSMul (Field.absoluteGaloisGroup k) M.V := ⟨hM.continuous_action⟩
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact subsingleton_continuousCohomology_of_forall_prime_cd_le M
    (local_cohomologicalDimensionAt_le_two k) hn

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
