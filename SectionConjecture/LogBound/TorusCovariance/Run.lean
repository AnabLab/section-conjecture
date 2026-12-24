import SectionConjecture.LogBound.TorusCovariance.Port

/-!
# Cancellation while appending fresh modes

Appendix `sec:junction`. Compare the running products
at every intermediate vertex.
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

/-- A pair of ordered transports on one space of labels and all
the mode indices used so far. -/
structure Run (s : Shape) (n : ℕ) where
  labels : Type
  [fin : Fintype labels]
  [dec : DecidableEq labels]
  act : GL s.Wire (ZMod n) →* Perm labels
  common : GL labels ℂ
  arc : GL labels ℂ

attribute [local instance] Run.fin Run.dec

namespace Run

/-- The two lists differ only by the endpoint change. -/
def Matches (t : Run s n) (x : Vertex s n) : Prop :=
  t.arc = label t.act x.first x.second * t.common

/-- Start with two identity matrices in identical coordinates. -/
def start : Run s n := ⟨m, p, 1, 1⟩

/-- A common initial marking gives the exact initial relation. -/
theorem begin_same (h : x.first = x.second) : (start p).Matches x := by
  change (1 : GL m ℂ) = label p x.first x.second * 1
  rw [h, label, same, map_one, map_one, one_mul]

variable (t : Run s n) (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
  {i : s.Q} (A B : Route n i x.y z.y)

/-- Extend the two products by one step on a fresh set of modes.
The auxiliary routes are independent. -/
def push (x z : Vertex s n) (A B : Route n i x.y z.y) : Run s n where
  labels := Fin D × t.labels
  act := extend t.act D
  common := A.port t.act v c D x.first z.first * keep D t.common
  arc := B.port t.act v c D x.second z.second * keep D t.arc

/-- Cancel the change at the joint vertex on every previous mode.
There is no constraint on the new mode count D. -/
theorem next (hv : Radicals.Tame n v) (hx : Small v c i x.y)
    (hz : Small v c i z.y) (h : t.Matches x) :
    (t.push v c D x z A B).Matches z := by
  unfold Matches at h ⊢
  simp only [push]
  rw [Route.covariance t.act v c D A B x.first x.second z.first z.second hv hx hz,
    h, map_mul, keep_label, extend_label, mul_assoc, inv_mul_cancel_left, mul_assoc]
  rfl

end Run

end
end SectionConjecture.LogBound.TorusCovariance
