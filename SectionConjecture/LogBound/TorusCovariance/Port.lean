import SectionConjecture.LogBound.TorusCovariance.Stationary
import SectionConjecture.LogBound.TorusCovariance.Between

/-!
# Arbitrary endpoint markings

Appendix `sec:junction`, equation `eq:wirecancel` extended to arbitrary
stationary markings at both ends.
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


variable {y z : s.Q → ℂˣ} {i : s.Q}

namespace Route

variable (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
  (A B : Route n i y z) (a a' : Endpoint n y) (b b' : Endpoint n z)

/-- The gate in the common stationary coordinates. -/
def basic : GL (Fin D × m) ℂ := Vertex.leg p v c D i A.left A.right

/-- Compare the auxiliary choices used at an ordered step. -/
theorem comparison (hv : Radicals.Tame n v) (hy : Small v c i y) (hz : Small v c i z) :
    basic p v c D B = extra p D A.right B.right * basic p v c D A *
      (extra p D A.left B.left)⁻¹ := by
  have e := Vertex.Step.equality p v c D (A.step B) hv hy hz
  simpa only [basic, extra, between, Vertex.move, shift, Vertex.χ, Vertex.offsets] using e

/-- The step in prescribed endpoint markings. -/
def port : GL (Fin D × m) ℂ :=
  extra p D A.right b * basic p v c D A * (extra p D A.left a)⁻¹

/-- The gate with arbitrary endpoint markings depends on the
relative change at its two ends. The auxiliary stationary choices
may be completely different. -/
theorem covariance (hv : Radicals.Tame n v) (hy : Small v c i y) (hz : Small v c i z) :
    port p v c D B a' b' = extra p D b b' * port p v c D A a b * (extra p D a a')⁻¹ := by
  rw [port, port, comparison p v c D A B hv hy hz]
  have split (f g l k : GL (Fin D × m) ℂ) :
      f * (g * l * k⁻¹) = f * g * l * k⁻¹ := by simp only [mul_assoc]
  rw [split, join, ← mul_assoc, ← mul_assoc, join]
  simp only [mul_assoc, ← _root_.mul_inv_rev, join]

/-- Independence of the stationary choices in fixed endpoint markings. -/
theorem independent (hv : Radicals.Tame n v) (hy : Small v c i y) (hz : Small v c i z) :
    port p v c D B a b = port p v c D A a b := by
  rw [covariance p v c D A B a a b b hv hy hz]
  simp [extra, same]

end Route

end
end SectionConjecture.LogBound.TorusCovariance
