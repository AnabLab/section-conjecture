import SectionConjecture.LogBound.TorusCovariance.Port

/-!
# Coincident endpoint values and arbitrary marked roots

Section 18 (`sec:code4`). The step from 1 to 1 has
equal underlying endpoints. Its frame change may still
be nontrivial.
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

/-- The stationary calculation using the same marking at both ends. -/
def stationary (b : Endpoint n z) : Route n i z z :=
  ⟨b, b, rfl, fun _ _ => rfl⟩

/-- A constant step in prescribed markings is exactly the
change of markings. This works at all jet cutoffs. -/
theorem constant (B : Route n i z z) (b f : Endpoint n z)
    (hv : Radicals.Tame n v) (hz : Small v c i z) :
    Route.port p v c D B b f = extra p D b f := by
  rw [Route.independent p v c D (stationary b) B b f hv hz hz]
  have he : Route.basic p v c D (stationary b : Route n i z z) = 1 :=
    rootTransport_self _ _ (IsPrimitiveRoot.coe_units_iff.mpr b.primitive) _
  rw [Route.port, he]
  change extra p D b f * 1 * (extra p D b b)⁻¹ = _
  simp [extra, same]

/-- An earlier label change is kept on every fresh mode when the
same wire action is used for the next step. -/
theorem lift (E : ℕ) (b f : Endpoint n z) :
    extra (extend p D) E b f = keep E (extra p D b f) := by
  rw [← keep_label, extend_label]

end
end SectionConjecture.LogBound.TerminalFrames
