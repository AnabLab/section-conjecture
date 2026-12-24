import SectionConjecture.LogBound.OrderedBounds.Step
import SectionConjecture.LogBound.TorusCovariance.Chain

/-!
# One bound for both paths and both directions

Section 23. Add the centre costs with their own Taylor
cutoffs. No entry is counted again when later modes are added.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker

open Polylogarithm FourierFrames TorusActions
variable [UltrametricAbsoluteValue ℂ] {L : Type} [Fintype L] [DecidableEq L]
    {N : ℕ} [NeZero N] {s : Shape} {i : s.Q}
    (p : GL s.Wire (ZMod N) →* Equiv.Perm L)
    {x o : Vertex s N}

attribute [local instance] Run.fin Run.dec

/-- The logarithmic bound computed from the underlying path.
The two lists share every original vertex. -/
def total : {x : Vertex s N} → Ordered ν o x → ℝ
  | _, .start => 0
  | z, .add (x := x) q i _ D _ _ _ _ => cost D (x.y i) (z.y i) + total q

/-- The two ordered products and both inverses satisfy exactly
the same bound, independently of the representation and markings. -/
theorem products (hN : ν (N : ℂ) = 1) (q : Ordered ν o x) :
    Bound (q.products p).common (total q) ∧ Bound (q.products p).arc (total q) := by
  induction q with
  | start => exact ⟨Bound.one, Bound.one⟩
  | @add x z q i c D A B hx hz ih =>
    exact ⟨(step (q.products p).act c D A hN hx hz x.first z.first).mul (ih.1.extended D),
      (step (q.products p).act c D B hN hx hz x.second z.second).mul (ih.2.extended D)⟩

end
end SectionConjecture.LogBound.OrderedBounds
