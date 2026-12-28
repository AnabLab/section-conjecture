import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Smooth points of the geometric special fibre are regular

Let `S` be a flat algebra of finite type over a discrete valuation ring `O`. If the geometric
special fibre `κ ⊗[O] S` is smooth at a rational point over a maximal ideal `p` of `S`, in the
form used by `NormalModel.IsSemistable` (its completed local ring is `κ⟦t⟧`), then `S` is
regular at `p`. Step 1 for #3707 uses this to exclude the smooth points at the singular points
of a sturdy model (`SturdyModel.exists_etale_node_chart_of_singular`).
-/

set_option autoImplicit false

namespace SectionConjecture.Standard

open IsLocalRing TensorProduct

/-- **Standard result.** A point of the special fibre of a flat family over a discrete
valuation ring at which the geometric special fibre is smooth is a regular point. Let `O` be
a discrete valuation ring, `S` a flat `O`-algebra of finite type, `p` a maximal ideal of `S`,
`κ` an algebraically closed field over the residue field of `O`, and `𝔫` a rational point of
`κ ⊗[O] S` over `p` whose completed local ring is isomorphic to `κ⟦t⟧`. Then the local ring
of `S` at `p` is regular.

The completed local ring at `𝔫` is regular, hence so is the local ring at `𝔫` (Stacks
Project, Lemma 15.45.4, Tag 07NY). It is flat over the local ring at `p` of the special fibre
`S ⧸ 𝔪 S`, where `𝔪` is the maximal ideal of `O`, and regularity descends along flat local
homomorphisms (Lemma 10.110.9, Tag 00OF). The local ring of `S` at `p` is flat over the regular
ring `O` with this regular closed fibre, so it is regular (Lemma 10.112.8, Tag 031E).
Not in Mathlib or TauCeti in this form. StacksFrontier proves the three steps
(`isRegularLocalRing_iff_adicCompletion_maximalIdeal`,
`IsRegularLocalRing.of_flat_of_isLocalHom`, `isRegularLocalRing_of_flat_of_closedFibre`), and
`NodeMiddle.flat_specialFibre` gives the flat map from the special fibre to `κ ⊗[O] S`. -/
theorem isRegularLocalRing_of_smooth_point {O S κ : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CommRing S] [Algebra O S] [Algebra.FiniteType O S]
    [Module.Flat O S] [Field κ] [IsAlgClosed κ] [Algebra O κ]
    (hκ : RingHom.ker (algebraMap O κ) = maximalIdeal O) (p : Ideal S) [p.IsMaximal]
    (𝔫 : Ideal (κ ⊗[O] S)) [𝔫.IsMaximal]
    (hrat : ∀ b, ∃ c : κ, b - algebraMap κ (κ ⊗[O] S) c ∈ 𝔫)
    (h𝔫 : ∀ s, (1 : κ) ⊗ₜ[O] s ∈ 𝔫 ↔ s ∈ p)
    (hsm : ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R),
      Nonempty (R ≃+* Localization.AtPrime 𝔫) ∧
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  sorry

end SectionConjecture.Standard
