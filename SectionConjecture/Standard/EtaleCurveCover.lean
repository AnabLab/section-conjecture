import SectionConjecture.Curves.Places
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Finite étale covers of a smooth proper curve in terms of function fields

Let `M/K` be the function field of a smooth proper curve `Y` over an algebraically closed field
`K`. The local rings of `Y` are the valuation subrings of `M` that contain `K` (the field `M`
itself is the local ring of the generic point). A finite étale cover of `Y` is normal, hence it
is the normalization of `Y` in its ring of rational functions `N`, a finite étale `M`-algebra.
So finite étale covers of `Y` are the same as finite étale `M`-algebras `N` such that for each
valuation subring `O ⊇ K` of `M` the integral closure of `O` in `N` is étale over `O`
(SGA 1, Exp. I, Cor. 9.11 and Exp. V, Prop. 8.2).
-/

namespace SectionConjecture.Standard

/-- `N` is the ring of rational functions of a finite étale cover of the smooth proper curve
with function field `M` over `K`. The cover need not be connected, so `N` is a finite product of
fields. -/
structure IsEtaleCurveCover (K M N : Type) [Field K] [Field M] [Algebra K M] [CommRing N]
    [Algebra M N] : Prop where
  finite : Module.Finite M N
  etale : Algebra.Etale M N
  etale_integralClosure : ∀ O : ValuationSubring M, (∀ c : K, algebraMap K M c ∈ O) →
    Algebra.Etale O (integralClosure O N)

end SectionConjecture.Standard
