import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.GlobalEulerProduct
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import SectionConjecture.Standard.BrauerReciprocity.Corestriction
import SectionConjecture.Standard.BrauerReciprocity.Factors
import SectionConjecture.Standard.BrauerReciprocity.Padic
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.BrauerReciprocity.Cyclic
import SectionConjecture.Standard.BrauerReciprocity.Inertia
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-! # The sum formula over the rational field -/

open TauCeti.ClassFieldTheory

namespace SectionConjecture.Standard

/-- **Standard result.** The reciprocity sum in the Albert–Brauer–Hasse–Noether
sequence for the rational field. See J. S. Milne, *Class Field Theory*, Chapter VIII,
Theorem 4.2 (p. 250) and Example 4.4(b), with `K = ℚ`.

Mathlib, openai/math and TauCeti were searched for the global sum formula. TauCeti
supplies the local invariant maps, and the ClassFieldTheory dependency states
reciprocity in terms of Artin maps. This needs further decomposition. -/
theorem finsum_invMap_rat_add_realInv_eq_zero (x : Br ℚ) :
    (∑ᶠ ℓ : Nat.Primes, invMap ℚ_[ℓ.val] (brBaseChange ℚ ℚ_[ℓ.val] x)) +
      realInv (brBaseChange ℚ ℝ x) = 0 := by
  sorry

end SectionConjecture.Standard
