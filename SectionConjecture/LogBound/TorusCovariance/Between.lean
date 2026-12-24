import SectionConjecture.LogBound.TorusCovariance.Parallel

/-!
# Compose arbitrary endpoint changes

Appendix `sec:junction`. Compose the normalized changes both on wires
and on the enlarged space of jets.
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


variable (D : ℕ) {y : s.Q → ℂˣ} (a b f : Endpoint n y)

/-- Change the root markings on the wire for a single fixed torus point. -/
def between : GL s.Wire (ZMod n) := normalized s (a.ratio b) (a.offsets b)

/-- Composition of the full normalized changes on wires. -/
theorem middle : between b f * between a b = between a f := by
  rw [between, between, composition, ← a.through b f, ← a.compose b f]
  rfl

/-- Identical root choices give the identity on every wire. -/
theorem same : between (s := s) a a = 1 := by
  have h := middle (s := s) a a a
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- A frame change represented on the present labels, before adding
a new jet order. -/
def label : GL m ℂ := matrix (p (between a b))

/-- A frame change represented on the enlarged label space. -/
def extra : GL (Fin D × m) ℂ := permuteJets D (p (between a b))

/-- Two successive changes of labels collapse to the endpoint change. -/
theorem join : extra p D b f * extra p D a b = extra p D a f := by
  rw [extra, extra, extra, ← map_mul, ← map_mul, middle]

/-- The label change at the beginning of the next step extends
the pending change from the previous step. -/
theorem extend_label : label (extend p D) a b = extra p D a b := extend_eq p D _

/-- Apply the previous change independently at each fresh mode. -/
theorem keep_label : keep D (label p a b) = extra p D a b := keep_matrix D _

end
end SectionConjecture.LogBound.TorusCovariance
