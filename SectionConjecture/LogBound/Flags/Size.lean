import SectionConjecture.LogBound.Flags.Source
import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform geometric distance bound in Theorem 17.4 (`thm:short`)

A single constant C dominates both the squared cold distance and
the squared speeds of the finitely many flags. The anchor at time t
has squared distance at most t²C. These bounds come from the cap in
Lemma 21.1 (`lem:depth`) and the wire sizes in §15.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- The RMS bound D is fixed as soon as the reading time is known. -/
def radius (t : ℕ) (C : ℝ) := Real.sqrt ((t : ℝ) ^ 2 * C + C)

/-- Theorem 17.4 (`thm:short`), uniformity in the tolerance. Use
`Geometric.upper` and nonnegativity of the restriction lengths to
bound the square of the distance by the squared anchor distance
plus the cap, then take a square root. -/
theorem Geometric.radius_le {t : ℕ} {C m : ℝ} {r : Reading}
    (s : Geometric t C m r) (hm : 0 ≤ m) (hs : r.anchorSq ≤ (t : ℝ) ^ 2 * C) :
    r.rms ≤ radius t C := by
  apply Real.le_sqrt_of_sq_le
  have h : 0 ≤ r.value + C := le_trans (by positivity) s.upper
  unfold Reading.value at h
  linarith only [hs, h]

end
end SectionConjecture.LogBound.Flags
