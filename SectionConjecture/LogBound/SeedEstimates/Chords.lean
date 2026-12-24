import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Chord and diagonal bounds for one seed

The CAT(0) estimates in [M], §K3.6, `eq:K3-square` and
`eq:K3-sides`. They retain the two side
errors separately, before normalization or averaging.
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

/-- For a right triangle, bound the other diagonal using
squared distances to the endpoints of the hypotenuse. -/
theorem diagonal (o p e u : X)
    (hr : dist o p ^ 2 = dist o e ^ 2 + dist p e ^ 2) :
    dist e u ^ 2 ≤ dist o u ^ 2 + dist p u ^ 2 := by
  let t : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have he := cn o p t e
  have hu := cn o p t u
  rw [dist_comm e o, dist_comm e p, hr] at he
  rw [dist_comm u o, dist_comm u p, hr] at hu
  have h := dist_triangle_right e u (chord o p t)
  have ht := pow_le_pow_left₀ dist_nonneg h 2
  have hc : (t : ℝ) = 1 / 2 := rfl
  rw [hc] at he hu
  linear_combination ht + 2 * he + 2 * hu +
    sq_nonneg (dist e (chord o p t) - dist u (chord o p t))

end
end SectionConjecture.LogBound.SeedEstimates
