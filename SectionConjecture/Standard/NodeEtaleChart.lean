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

/-- The étale local structure of a family of curves at a node of its geometric special fibre.
Let `O` be a discrete valuation ring, `S` a flat `O`-algebra of finite type, and `p` a maximal
ideal of `S` over which the geometric special fibre has an ordinary double point: for an
algebraically closed field `κ` over the residue field of `O`, the completed local ring of
`κ ⊗[O] S` at a rational point `𝔫` over `p` is isomorphic to `κ⟦x, y⟧ ⧸ (x y)`. Then there are
a discrete valuation ring `D` with a uniformizer `π`, an element `b` of `D` that is `0` or
`π ^ n` with `n > 0`, an étale `S`-algebra `A` that is étale over `D[u, v] ⧸ (u v - b)`, and a
prime `q` of `A` over `p` that contains `u` and `v`.

This is Stacks Project, Lemma 55.14.2 (Tag 0CDD), at a singular point of the fibre. StacksFrontier
proves that lemma for at-worst-nodal families
(`Stacks.Models.exists_etale_nodalChart_pow_uniformizer_of_isAtWorstNodal`, in
`StacksFrontier/AlgebraicGeometry/Curves/Models/SemistableNodalChartOfNodal.lean`), but no module
under `StacksFrontier/AlgebraicGeometry/Curves/` is among the Stacks sources that this project
supports (`scripts/Stacks-sources.txt`); #4568 asks for them. Once they are available, derive
this lemma from that theorem, applied to the nodal locus of `Spec S → Spec O`
(`AlgebraicGeometry.nodalLocus`, Lemma 53.20.5, Tag 0DSC), with two bridges:
* `p` lies in the nodal locus. A ring isomorphism of completions suffices: it determines a split
  node (Tag 0CBW), and the residue field of `p` is separable over that of `O` (Tag 0C4D).
  StacksFrontier's criterion asks for a `k`-algebra isomorphism over `AlgebraicClosure k`.
* The étale chart `U → Spec S`, `U → Spec (D[u, v] ⧸ (u v - b))` with a point `x'` over `p`
  gives `A` and `q`: an affine open neighbourhood of `x'`. The point `x'` is singular in its
  fibre, since `p` is and étale maps preserve smoothness of fibres, so it maps to the origin,
  and `n > 0`.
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
