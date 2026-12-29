import SectionConjecture.LogBound.ScalarGates.RelativeRun

/-!
# Both endpoint changes of an ordered scalar transport

The scalar junction in pojunction 154–201. Keep the permutation at
the initial point as well as the final one. Each intermediate change
then cancels on all preceding Taylor modes. The same cancellation works
for relative gates since rescaling acts only on the fresh modes.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix TorusActions
open Equiv (Perm)

variable {s : Shape} {n : ℕ} [NeZero n] {o x z : Vertex s n} {v : AbsoluteValue ℂ ℝ}

attribute [local instance] Run.fin Run.dec

/-- Change the starting marking before the arc transport or the final
marking after the common transport. The two products agree exactly. -/
def Run.EndpointSquare (t : Run s n) (o x : Vertex s n) : Prop :=
  t.arc * label t.act o.first o.second = label t.act x.first x.second * t.common

namespace Run

private theorem next_square (t : Run s n) (D : ℕ) (h : t.EndpointSquare o x)
    (A B : GL (Fin D × t.labels) ℂ)
    (step : B = extra t.act D z.first z.second * A * (extra t.act D x.first x.second)⁻¹) :
    B * keep D t.arc * label (extend t.act D) o.first o.second =
      label (extend t.act D) z.first z.second * (A * keep D t.common) := by
  unfold EndpointSquare at h
  rw [extend_label, extend_label, ← keep_label, mul_assoc, ← map_mul, h, map_mul, keep_label,
    step, mul_assoc, inv_mul_cancel_left, mul_assoc]

/-- Append an ordinary step with arbitrary auxiliary routes. -/
theorem EndpointSquare.push {t : Run s n} (h : t.EndpointSquare o x)
    (c : s.Code) (D : ℕ) {i : s.Q} (A B : Route n i x.y z.y)
    (hv : Radicals.Tame n v) (hx : Small v c i x.y) (hz : Small v c i z.y) :
    (t.push v c D x z A B).EndpointSquare o z :=
  next_square t D h _ _ (Route.covariance t.act v c D A B x.first x.second z.first z.second
    hv hx hz)

/-- Append a relative step, retaining exactly the original two permutations. -/
theorem EndpointSquare.pushRel {t : Run s n} (h : t.EndpointSquare o x)
    (c : s.Code) (D : ℕ) {i : s.Q} (A B : Route n i x.y z.y)
    (hv : Radicals.Tame n v) (hx : Small v c i x.y) (hz : Small v c i z.y) :
    (t.pushRel v c D x z A B).EndpointSquare o z :=
  next_square t D h _ _ (Route.relPort_covariance t.act v c D A B x.first x.second z.first
    z.second hv hx hz)

end Run

variable {m : Type} [Fintype m] [DecidableEq m] (p : GL s.Wire (ZMod n) →* Perm m)

/-- The absolute and relative calculations need the same endpoint
changes, even if the two initial markings are different. -/
theorem Ordered.endpoint_squares (q : Ordered v o x) (hv : Radicals.Tame n v) :
    (q.products p).EndpointSquare o x ∧ (q.relProducts p).EndpointSquare o x := by
  induction q with
  | start =>
    have init : (Run.start p).EndpointSquare o o := by
      change (1 : GL m ℂ) * label p o.first o.second = label p o.first o.second * 1
      rw [one_mul, mul_one]
    exact ⟨init, init⟩
  | add q i c D A B hx hz ih =>
    exact ⟨ih.1.push c D A B hv hx hz, ih.2.pushRel c D A B hv hx hz⟩

end
end SectionConjecture.LogBound.TorusCovariance
