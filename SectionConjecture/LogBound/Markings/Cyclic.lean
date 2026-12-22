import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Transport of cyclic choices in a marked chart

For the dyadic charts the section, carry and borrow formulas are in
OAI `PeriodBounds/ResidueLength/CyclicCharts.lean` via
`CyclicCoordinates.Claims.of_prerequisites`. Lemma 20.1(2) additionally
needs naturality when the cyclic generators and their chosen lifts are
transported. Here the kernel component is written in the ambient group,
so there is no choice of an identification of the kernel.
-/

namespace SectionConjecture.LogBound.Cyclic

noncomputable section

variable {I X Y Q Q' : Type*} [Fintype I] [DecidableEq I] {n : I → ℕ} [∀ i, NeZero (n i)]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Q] [AddCommGroup Q']

/-- Coordinates of Lemma 20.1, with quotient written in cyclic coordinates
by `c`. The second component is x minus the lift with least residues. -/
def split (π : X →+ Q) (c : Q ≃+ (∀ i, ZMod (n i))) (u : I → X) (x : X) : Q × X :=
  (π x, x - ∑ i, (c (π x) i).val • u i)

/-- **Open.** Lemma 20.1(2) (`lem:camaps`), addendum Proposition 33(b)
(`prop:cyclic`). An isomorphism of extensions carrying each chosen
generator and lift to the corresponding one intertwines the two splittings.
The hypothesis concerns the generators, before identifying the residue
coordinates of general elements. -/
theorem natural (π : X →+ Q) (π' : Y →+ Q') (c : Q ≃+ (∀ i, ZMod (n i)))
    (c' : Q' ≃+ (∀ i, ZMod (n i))) (u : I → X) (u' : I → Y)
    (hu : ∀ i, π (u i) = c.symm (Pi.single i 1))
    (hu' : ∀ i, π' (u' i) = c'.symm (Pi.single i 1))
    (φ : X ≃+ Y) (ψ : Q ≃+ Q') (comm : ∀ x, π' (φ x) = ψ (π x))
    (carry : ∀ i, φ (u i) = u' i) (x : X) :
    split π' c' u' (φ x) = Prod.map ψ φ (split π c u x) := by
  sorry

end

end SectionConjecture.LogBound.Cyclic
