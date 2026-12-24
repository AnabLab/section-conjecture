import SectionConjecture.LogBound.TorusCovariance.Run

/-!
# The finite-place scalar identity

The arithmetic identity of Appendix `sec:junction`, Proposition `prop:scajunction`,
under the stated small-argument bounds and equality of the torus variables.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction


variable {x z : Vertex s n}

variable (v : AbsoluteValue ℂ ℝ) (o : Vertex s n)

attribute [local instance] Run.fin Run.dec

/-- Finite list of coordinate steps. The code and the number of
fresh modes may change at each step. -/
inductive Ordered : Vertex s n → Type
  | start : Ordered o
  | add {x z : Vertex s n} (q : Ordered x) (i : s.Q) (c : s.Code) (D : ℕ)
      (A B : Route n i x.y z.y) (hx : Small v c i x.y) (hz : Small v c i z.y) :
      Ordered z

namespace Ordered

variable {v o}

/-- Construct a step from equality off its axis and bounds on
the original monomials. No simultaneous choice of charts is needed. -/
def step (q : Ordered v o x) (z : Vertex s n) (i : s.Q) (c : s.Code) (D : ℕ)
    (he : ∀ j, j ≠ i → x.y j = z.y j) (hx : Small v c i x.y) (hz : Small v c i z.y) :
    Ordered v o z :=
  .add q i c D (Route.arrange x.first z.first he) (Route.arrange x.second z.second he) hx hz

/-- The two products with the chronological order of the actions,
using one new Taylor factor at each step. -/
def products {x : Vertex s n} : Ordered v o x → Run s n
  | .start => Run.start p
  | .add q _ c D A B _ _ => (products q).push v c D _ _ A B

/-- Exact identity of ordered products at the matched evaluation,
before taking limits or computing a distance. -/
theorem identity (q : Ordered v o x) (hv : Radicals.Tame n v) (h : o.first = o.second) :
    (products p q).Matches x := by
  induction q with
  | start => exact Run.begin_same p h
  | add q i c D A B hx hz ih =>
    exact Run.next (products p q) v c D A B hv hx hz ih

end Ordered

end
end SectionConjecture.LogBound.TorusCovariance
