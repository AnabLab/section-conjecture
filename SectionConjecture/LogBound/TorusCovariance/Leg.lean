import SectionConjecture.LogBound.TorusCovariance.Match
import SectionConjecture.LogBound.TorusCovariance.Vertices

/-!
# The two actual transports on a coordinate step

Appendix `sec:junction`. Allow all choices of the generator and variable
roots, with the untouched ones constant along either path.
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


namespace Vertex

variable (v : AbsoluteValue ℂ ℝ) (c : s.Code) (D : ℕ)
  {x z : Vertex s n} {i : s.Q}

/-- One coordinate step, in the first or the second marking. -/
def leg (i : s.Q) {y y' : s.Q → ℂˣ} (a : Endpoint n y) (b : Endpoint n y') :=
  rootTransport D p a.ζ.val (actual v c i a) (actual v c i b)

/-- Apply the normalized covariance at both ends of an ordered step. -/
theorem Step.equality (h : x.Step z i) (hv : Radicals.Tame n v)
    (hx : Small v c i x.y) (hz : Small v c i z.y) :
    leg p v c D i x.second z.second =
      z.move p D * leg p v c D i x.first z.first * (x.move p D)⁻¹ := by
  have hζ := IsPrimitiveRoot.coe_units_iff.mpr x.first.primitive
  have he := related v c i z.first z.second hv hz
  rw [← h.gen₁, ← h.gen₂] at he
  have hu : z.first.ratio z.second = x.first.ratio x.second := h.generator.symm
  rw [hu] at he
  rw [leg, leg, move, move, ← h.generator]
  exact relabel p hζ D (related v c i x.first x.second hv hx) he h.off

end Vertex

end
end SectionConjecture.LogBound.TorusCovariance
