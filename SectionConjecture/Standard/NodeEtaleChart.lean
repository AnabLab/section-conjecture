import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TemperedFundamentalGroups.SemistableReduction.Node

/-!
# Étale charts at the nodes of a family of curves

Let `S` be a flat algebra of finite type over a discrete valuation ring `O`, and `p` a maximal
ideal of `S` at which the geometric special fibre has an ordinary double point, in the form
used by `NormalModel.IsSemistable`. Then an étale neighbourhood of `p` is étale over the local
model `D[u, v] ⧸ (u v - b)` of a node over a discrete valuation ring `D`, with `p` over its
origin. Step 1 for #3707 uses this at the singular points of a sturdy model
(`SturdyModel.exists_etale_node_chart_of_singular`).
-/

set_option autoImplicit false

namespace SectionConjecture.Standard

open IsLocalRing TensorProduct SemistableReduction

/-- **Standard result.** (The étale local structure of a family of nodal curves at a node.) Let
`O` be a discrete valuation ring, `S` a flat `O`-algebra of finite type, and `p` a maximal
ideal of `S` over which the geometric special fibre has an ordinary double point: for an
algebraically closed field `κ` over the residue field of `O`, the completed local ring of
`κ ⊗[O] S` at a rational point `𝔫` over `p` is isomorphic to `κ⟦x, y⟧ ⧸ (x y)`. Then there are
a discrete valuation ring `D` with a uniformizer `π`, an element `b` of `D` that is `0` or
`π ^ n` with `n > 0`, an étale `S`-algebra `A` that is étale over `D[u, v] ⧸ (u v - b)`, and a
prime `q` of `A` over `p` that contains `u` and `v`.

Near `p`, `Spec S` is at-worst-nodal of relative dimension `1` over `O` (Stacks Project,
Section 53.20, Tag 0C58), and `p` is a singular point of its fibre; the residue field of `p`
is separable over that of `O` (Lemma 53.19.7, Tag 0C4D). By Lemma 55.14.2 (Tag 0CDD), whose
singular case rests on Lemma 53.21.1 (Tag 0CBY), there are an étale extension `O ⊆ D` of
discrete valuation rings, an étale neighbourhood of `p` and an étale map from it to
`Spec (D[u, v] ⧸ (u v))` or to `Spec (D[u, v] ⧸ (u v - π ^ n))`. A point over `p` is singular
in its fibre, so it maps to the origin, and `n > 0`. Only `D`, `b`, an affine neighbourhood
`A` and its prime `q` are kept here. The isomorphism of completed local rings is one of rings;
it determines the node, because the maximal ideal and the two branches are intrinsic.
Searched Mathlib, TauCeti, openai/math and StacksFrontier: none has the local structure of
nodal families (Tags 0CBY and 0CDD) or of their completions (Tag 0CBX).
This needs further decomposition. -/
theorem exists_etale_node_chart_of_node {O S κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [Algebra O S] [Algebra.FiniteType O S]
    [Module.Flat O S] [Field κ] [IsAlgClosed κ] [Algebra O κ]
    (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O) (p : Ideal S) [p.IsMaximal]
    (𝔫 : Ideal (κ ⊗[O] S)) [𝔫.IsMaximal]
    (hrat : ∀ b, ∃ c : κ, b - algebraMap κ (κ ⊗[O] S) c ∈ 𝔫)
    (h𝔫 : ∀ s, (1 : κ) ⊗ₜ[O] s ∈ 𝔫 ↔ s ∈ p)
    (hnd : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      Nonempty (R ≃+* Localization.AtPrime 𝔫) ∧
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* MvPowerSeries (Fin 2) κ ⧸
        Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)})) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsDiscreteValuationRing D)
      (π b : D), Irreducible π ∧ (b = 0 ∨ ∃ n : ℕ, 0 < n ∧ b = π ^ n) ∧
      ∃ (A : Type) (_ : CommRing A) (_ : Algebra S A) (_ : Algebra.Etale S A)
        (_ : Algebra (Node D b) A) (_ : Algebra.Etale (Node D b) A)
        (q : Ideal A) (_ : q.IsPrime), q.under S = p ∧
          Node.u b ∈ q.under (Node D b) ∧
          Node.v b ∈ q.under (Node D b) := by
  sorry

end SectionConjecture.Standard
