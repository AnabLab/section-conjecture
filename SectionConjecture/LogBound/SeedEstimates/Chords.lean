import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Chord estimate for one seed

The CAT(0) estimate in [M], §K3.6, `eq:K3-recover`. Keep
the two side errors separate before normalization or averaging.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {X : Type*} [MetricSpace X] [Space X]

/-- The auxiliary point `e` is on the external ray. Use its
right angle at the original operand and compare the two chords
ending at `q`. No point is assumed fixed under a gate. -/
theorem two_chords (o p e u q : X) (t : unitInterval)
    (he : e = chord o q t)
    (hr : dist p q ^ 2 = dist p e ^ 2 + dist e q ^ 2) :
    dist p (chord u q t) ^ 2 ≤
      (t : ℝ) * dist p e ^ 2 + (1 - (t : ℝ)) * dist p u ^ 2 +
        (1 - (t : ℝ)) ^ 2 * dist o u ^ 2 - (1 - (t : ℝ)) * dist e u ^ 2 := by
  refine (cn u q t p).trans ?_
  have hu := cn o q t u
  rw [← he, dist_comm u e, dist_comm u o] at hu
  rw [hr, show dist e q = (1 - (t : ℝ)) * dist o q by rw [he, dist_chord_right]]
  have ht := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * hu

end
end SectionConjecture.LogBound.SeedEstimates
