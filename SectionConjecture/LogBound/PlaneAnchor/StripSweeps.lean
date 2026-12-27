import SectionConjecture.LogBound.PlaneAnchor.StripDerivative
import SectionConjecture.LogBound.PlaneAnchor.FaceConnection

/-!
# The tangential derivative of the regular plane matrix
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

/-- One plot for every small nonzero transverse parameter. The starting
sheet may vary arbitrarily, including under a change of the smooth lift. -/
def Sweeps (y : ℂ × ℂ → X) (b : ℂ) (G : ℂ → Matrix n n ℂ) : Prop :=
  Tendsto (fun r => y (0, r)) (𝓝[≠] (0 : ℂ)) (𝓝 x) ∧
  ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ τ, Nonempty (S.Motion (fun t => y (t, r))
    (fun t => τ + b * t) (G r))

variable {S} {y : ℂ × ℂ → X} {b : ℂ} {G : ℂ → Matrix n n ℂ}
    (lift : PlotLaw J) (sheet : SheetLaw V) (hc : Continuous V.P)

include lift sheet hc in
theorem Sweeps.derivatives (D : S.Sweeps y b G) :
    ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ τ : ℂ, ∀ i j,
      HasDerivAt (fun t : ℂ => ((1 + (τ + b * t) • S.N.map φ) * S.U (y (t, r))) i j)
        (((1 + τ • S.N.map φ) * S.U (y (0, r)) * G r) i j) 0 := by
  filter_upwards [D.2, D.1.eventually S.domain_mem] with r hr inside
  obtain ⟨τ, ⟨m⟩⟩ := hr
  exact ⟨τ, by simpa only [mul_zero, add_zero] using m.derivative lift sheet hc inside⟩

include lift sheet hc in
/-- The derivative in a tangential direction is computed in the regular
chart itself. This gives the local equation for the projected panel. -/
theorem Sweeps.tangential (D : S.Sweeps y 0 G)
    (hy : y (0, 0) = x) (hu : ∀ i j, AnalyticAt ℂ (fun z => S.U (y z) i j) (0, 0)) :
    ∃ T : ℂ → Matrix n n ℂ, (∀ i j, AnalyticAt ℂ (fun r => T r i j) 0) ∧
      (∀ᶠ r in 𝓝[≠] (0 : ℂ), T r = G r) ∧
      ∀ i j, HasDerivAt (fun z : ℂ => S.U (y (z, 0)) i j)
        ((S.U x * T 0) i j) 0 := by
  have unit : IsUnit (S.U (y (0, 0))) := by rw [hy]; exact S.unit
  obtain ⟨T, hT, hG, der⟩ := face_connection (S.N.map φ) (by rw [sq, S.square_map])
    0 (S.U ∘ y) G hu unit (D.derivatives lift sheet hc)
  exact ⟨T, hT, hG, by simpa only [Function.comp_apply, hy, zero_smul, sub_zero] using der⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
