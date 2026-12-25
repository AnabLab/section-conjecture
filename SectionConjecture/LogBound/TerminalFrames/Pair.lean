import SectionConjecture.LogBound.TerminalFrames.Closed

/-!
# Cancel the intermediate root change exactly

Section 18, finite place. Give the steps separate mode
registers. The two codes need not agree at any monomial.
Only the original variable coordinates of the junction
must be shared.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance

variable {S : Shape} {n : ℕ} [NeZero n]
    {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod n) →* Equiv.Perm L)
    {v : AbsoluteValue ℂ ℝ} {x z : S.Q → ℂˣ} {i : S.Q}
    (c : S.Code) (D : ℕ)
variable (c' : S.Code) (E : ℕ) (A A' : Route n i x z)
    (B : Route n i z z) (b : Endpoint n z)

/-- The two gates in traversal order with the actual
intermediate roots. A is a reference marking for the endpoints,
while A' and B provide the auxiliary stationary choices. -/
def pair (v : AbsoluteValue ℂ ℝ) : GL (Fin E × Fin D × L) ℂ :=
  Route.port (extend p D) v c' E B b A.right *
    keep E (Route.port p v c D A' A.left b)

/-- Changing the middle marking to the final one makes the
second step constant, with no effect on the composite. -/
theorem cancel (hv : Radicals.Tame n v)
    (hx : Small v c i x) (hz : Small v c i z) (hz' : Small v c' i z) :
    pair p c D c' E A A' B b v = keep E (Route.basic p v c D A) := by
  rw [pair, constant (extend p D) c' E B b A.right hv hz', lift,
    Route.independent p v c D A A' A.left b hv hx hz, ← map_mul, Route.port,
    ← mul_assoc, ← mul_assoc, join]
  simp [extra, same]

end
end SectionConjecture.LogBound.TerminalFrames
