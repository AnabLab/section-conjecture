import SectionConjecture.LogBound.OrderedBounds.Path

/-!
# Total number of active Taylor slots

Section 23. At fixed original endpoints a bound on the
sum of the cutoffs in cloud units suffices.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker

open Polylogarithm FourierFrames TorusActions
variable [UltrametricAbsoluteValue ℂ] {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} {s : Shape} {i : s.Q}
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)
    {x o : Vertex s N}

attribute [local instance] Run.fin Run.dec

/-- Add the Taylor cutoffs along the original path. -/
def slots : {x : Vertex s N} → Ordered ν o x → ℕ
  | _, .start => 0
  | _, .add q _ _ D _ _ _ _ => D + slots q

/-- The largest log size at any active pair of endpoints. -/
def peak : {x : Vertex s N} → Ordered ν o x → ℝ
  | _, .start => 0
  | z, .add (x := x) q i _ _ _ _ _ _ => max (size (x.y i) (z.y i)) (peak q)

/-- The slope times the sum of cutoffs controls the total
regardless of the number of passive labels. -/
theorem majorant {B : ℝ} (q : Ordered ν o x) (h : peak q ≤ B) :
    total q ≤ 3 * (slots q : ℝ) * B := by
  induction q with
  | start => simp [total, slots]
  | @add x z q i c D A B' hx hz ih =>
    rw [peak, max_le_iff] at h
    rw [total, slots, Nat.cast_add, mul_add, add_mul]
    apply add_le_add _ (ih h.2)
    rw [cost, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)

end
end SectionConjecture.LogBound.OrderedBounds
