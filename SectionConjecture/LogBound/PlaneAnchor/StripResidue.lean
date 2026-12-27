import SectionConjecture.LogBound.PlaneAnchor.StripSweeps
import SectionConjecture.LogBound.PlaneAnchor.AlgebraicFace

/-!
# One algebraic residue on the entire marked plane face
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink
open Matrix Filter Topology Set
open scoped Matrix.Norms.Elementwise

variable {J : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {V : Panel 2 J n} {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w)

local notation "φ" => algebraMap ℚ ℂ

open Polynomial

/-- Specialization of the Euler equation for the scale of the logarithm.
The analytic extension of the connection is needed for descent. -/
def EulerLaw (n : Type) [Fintype n] [DecidableEq n] (c : ℂ) : Prop :=
  ∀ (A : Matrix n n ℂ), A ^ 2 = 0 → ∀ U G : ℂ → Matrix n n ℂ,
    (∀ i j, AnalyticAt ℂ (fun w => U w i j) 0) → IsUnit (U 0) →
    (∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ τ : ℂ, ∀ i j,
      HasDerivAt (fun z : ℂ => ((1 + (τ + c⁻¹ * z) • A) * U (w * Complex.exp z)) i j)
        (((1 + τ • A) * U w * G w) i j) 0) →
    ∃ T : ℂ → Matrix n n ℂ, (∀ i j, AnalyticAt ℂ (fun w => T w i j) 0) ∧
      (∀ᶠ w in 𝓝[≠] (0 : ℂ), T w = G w) ∧ A * U 0 = c • (U 0 * T 0)

/-- Clearing the transverse pole entrywise over the full face. -/
def DescentLaw (D : Hall) (n : Type) : Prop :=
  ∀ (G T : D.Pt → ℂ → Matrix n n ℂ),
    (∀ s i j, ContinuousAt (fun w => T s w i j) 0) →
    (∀ s, ∀ᶠ w in 𝓝[≠] (0 : ℂ), T s w = G s w) →
    (∀ i j, ∃ (P H : Polynomial D.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ s : D.Pt, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (P.map s.toRingHom).eval w = w ^ k * (H.map s.toRingHom).eval w * G s w i j) →
    ∃ R : Matrix n n D.A, ∀ s : D.Pt, R.map s.toRingHom = T s 0

/-- One algebraic residue for all marked strips of the full face.
It gives the plane equation for the continued frame with the same
choice of sign and scale as in the local expansions. -/
theorem residue {D : Hall} (T : ∀ s : D.Pt, MarkedStrip V (s, (0 : ℂ)) Prod.snd)
    (lift : PlotLaw J) (sheet : SheetLaw V) (hc : Continuous V.P)
    {c : ℂ} (euler : EulerLaw n c) (descend : DescentLaw D n)
    (G : D.Pt → ℂ → Matrix n n ℂ)
    (hu : ∀ s i j, AnalyticAt ℂ (fun w => (T s).U (s, w) i j) 0)
    (motion : ∀ s, (T s).Sweeps (fun p => (s, p.2 * Complex.exp p.1)) c⁻¹ (G s))
    (rat : ∀ i j, ∃ (P H : Polynomial D.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ s : D.Pt, ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (P.map s.toRingHom).eval w = w ^ k * (H.map s.toRingHom).eval w * G s w i j) :
    ∃ R : Matrix n n D.A, ∀ u : D.Mark, let x := D.loc u
      (T x).N.map φ * (T x).U (x, 0) = c • ((T x).U (x, 0) * R.map (D.eval u)) := by
  have at_point (s : D.Pt) := euler ((T s).N.map φ) (by rw [sq, (T s).square_map])
    (fun w => (T s).U (s, w)) (G s) (hu s) (T s).unit
    (by simpa only [Complex.exp_zero, mul_one] using (motion s).derivatives lift sheet hc)
  choose W hW equal eq using at_point
  obtain ⟨R, hR⟩ := descend G W (fun s i j => (hW s i j).continuousAt) equal rat
  refine ⟨R, fun u => ?_⟩
  dsimp only [Hall.eval]
  rw [hR]
  exact eq _

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
