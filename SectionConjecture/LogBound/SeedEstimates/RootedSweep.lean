import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Interpolation

/-!
A jet-preserving change of the actual line in #2721, #3672, #2098.
The straight return is the one in Good.note, with τ including the turn.
The paid line is d(w) + w² H(w). Its radial restriction at u uses the
horizontal parameter u*s and the vertical parameter u*w.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

variable {O : VariationTuple} {φ : Move} {s τ : ℂ}

/-- At u the correction is evaluated on the radial leg. It is fixed
before choosing the transverse z in the comparison disk. -/
abbrev Correction (O : VariationTuple) := ∀ j, I → Option (O.t j).ι → ℂ

def point (_f : O.RayLift φ s τ) (H : Correction O) (z : ℂ) (j : O.J) (u : I) :=
  splice ((O.a j).line φ s u) ((u : ℝ) * Puiseux.q τ) +
    (((u : ℝ) : ℂ)^2*Puiseux.q τ*z) • H j u

def logCoord (H : Correction O) (τ z : ℂ) (j : O.J) (u : I) : ℂ :=
  rayLog τ u + Complex.log (1 + (u : ℝ)*z*H j u none) / (2 * π * Complex.I)

/-- Besides avoidance on the closed sweep disk, keep the normalized
vertical units in the principal log chart for the full radial family. -/
structure Clear (f : O.RayLift φ s τ) (H : Correction O) (r : ℝ) : Prop where
  cont (j) : Continuous (H j)
  good (z : ℂ) : ‖z‖ ≤ r → ∀ j u, point f H z j u ∈ (O.B j).good
  small (z : ℂ) : ‖z‖ ≤ r → ∀ j (u : I), ‖(u : ℝ)*z*H j u none‖ < 1/2

/-- The same tangential start as f. The unit on the new leg has
logarithm tending to zero at u = 0. This includes the angular branch,
even after changing τ by an integer. -/
structure End (f : O.RayLift φ s τ) (H : Correction O) (z : ℂ) where
  mark : O.Mark
  ray (j : O.J) : Tangent.Ray (O.B j).A
  point_X (j : O.J) (u : I) (a : Option (O.t j).ι) :
    (ray j).point u ((O.B j).X a) = point f H z j u a
  root (j : O.J) (u : I) : (ray j).z u = logCoord H τ z j u
  runs (j) : (O.B j).edge.Runs (ray j) (f j).x.toRingHom (O.loc mark j)

variable [Tangent.Current] {f : O.RayLift φ s τ} {H : Correction O} {r : ℝ}

def End.route {z} (p : End f H z) : O.Route O.home p.mark :=
  fun j => (O.B j).edge.up (O.a j).runs (p.runs j) (Tangent.via φ (f j).via)

variable {L : TensorBand} (V : TensorPresentation O L.n)

def End.paid {z} (p : End f H z) : Smooth L.n :=
  ⟨V.F p.mark, V.B, VariationTuple.padic (V.tr p.route)⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
