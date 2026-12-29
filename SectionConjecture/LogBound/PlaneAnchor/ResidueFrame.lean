import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Coordinates of a kernel adapted to selected rows

The two matrix identities make the construction stable under specialization,
including at points where the original choice of pivots might have changed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open Matrix

variable {G n R : Type} [Fintype G] [Fintype n] [DecidableEq n] [CommRing R]

/-- The columns of W span the kernel of M with coordinate map T. The
high coordinates of T ignore the low entries of the original vector. -/
structure ResidueFrame (M : Matrix G n R) (low : Set n) (m : ℕ) where
  W : Matrix n (Fin m) R
  T : Matrix (Fin m) n R
  Z : Matrix n G R
  first : Set (Fin m)
  vanish : M * W = 0
  left : T * W = 1
  span : W * T + Z * M = 1
  forward : ∀ j ∈ first, ∀ i ∉ low, W i j = 0
  backward : ∀ j ∉ first, ∀ i ∈ low, T j i = 0

/-- Choose a basis of the kernel beginning with a basis of its
intersection with the coordinate subspace on low. Extend the coordinate
functionals of the remaining columns through the projection off low,
and extend the others arbitrarily. Since 1 − W T kills the kernel,
it factors through M. The rows of M need not be independent.
See trperiod, Lemma `lem:gen`. -/
theorem residue_frame {K : Type} [Field K] (M : Matrix G n K) (low : Set n) :
    ∃ m, Nonempty (ResidueFrame M low m) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
