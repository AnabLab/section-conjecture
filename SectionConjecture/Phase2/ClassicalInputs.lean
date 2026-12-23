import SectionConjecture.Inputs.Classical
import SectionConjecture.Phase2.Bogomolov
import SectionConjecture.Phase2.Jacobians
import SectionConjecture.Standard.Endomorphisms
import SectionConjecture.Standard.Faltings

/-!
# The classical inputs are theorems

Every field of `ClassicalInputs` is proved in Lean. The main theorem uses this proof, so it
assumes none of them.
-/

namespace SectionConjecture.Phase2

/-- The classical results that the two halves of the proof take as a hypothesis: existence of
Jacobians, the integral endomorphism theorem, Faltings' two theorems on Tate modules, and
Bogomolov's theorem on scalars. -/
theorem classicalInputs : ClassicalInputs where
  jacobians := jacobiansExist
  logarithm :=
    { integral := Standard.integralEndomorphisms
      semisimple := Standard.faltings_semisimplicity
      commutant := Standard.faltings_commutant
      scalar := bogomolov }

end SectionConjecture.Phase2
