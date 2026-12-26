import SectionConjecture.LogBound.PlaneAnchor.LinkEndpoint
import SectionConjecture.LogBound.PlaneAnchor.PathLift
import SectionConjecture.LogBound.CurveAnchor.AnalyticLeg

/-!
# Transport on the corrected lifts along a face path

The two changes recorded at each ray are the ones used for transport.
The moving plane frame contributes `E * B⁻¹` from the two endpoint
markings, while the Legendre multiplier has logarithm zero on the face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily CurveAnchor Matrix Filter
open scoped unitInterval Topology Kronecker Matrix.Norms.Elementwise

variable [Current] {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {H U J : Hall} {e : Edge H.A U.A} {s t : H.Mark}
    {n : Type} [DecidableEq n] [Fintype n] {F : H.Mark → LinkFrame n}
    {V : Panel 2 J n} {L : Panel 2 (line K).H Ix}
    {D : Coeff J n} {R : Coeff (line K).H Ix} {f : Pass U J} {g : Pass U (line K).H}
    {a : MarkedRay U e (H.eval s)} {b : MarkedRay U e (H.eval t)}

/-- Obtain the two factor equations on a single strip. The regular values
and the endpoint corrections are those of the lifted strip itself. -/
def pathLift (M : (F s).Lift (D.pull f) (R.pull g) a)
    (M' : (F t).Lift (D.pull f) (R.pull g) b)
    (dT : D.toArithmeticSystem = V.toArithmeticSystem)
    (rT : R.toArithmeticSystem = L.toArithmeticSystem)
    (p : Path (H.loc s) (H.loc t))
    (A : Legendre.Frame L) (C : Legendre.Coordinate e g) (h₀ : e.base C.u = 1)
    (hA : A.A.Changes a g (C.value a) 0 M.C) (hB : A.A.Changes b g (C.value b) 0 M'.C)
    (P Q : I → J.Mark) (m : I → I → J.Mark) (B : I → GL n ℚ)
    (U₀ : I → GL n ℂ) (hu : Continuous fun i => (U₀ i).val)
    (hB₀ : ∀ i u, H.loc u = p i →
      (B i).val.map (algebraMap ℚ ℂ) * (U₀ i).val = (F u).U.val)
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i)) (P i) d = M.B)
    (hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (b.lift i)) (Q i) d = M'.B)
    (hc : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (m i 0) (P i) d = B 0)
    (he : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (m i 1) (Q i) d = B 1)
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i,
      Follows J (f.sendLift _ _ ((cut a i hi).up (cut b i hi) (H.sail ⟦p⟧))) (m i))
    : PathLift F M M' p := by
  refine ⟨U₀, hu, B, hB₀, ?_, ?_⟩
  · rw [Coeff.pull_toArithmeticSystem, dT]
    exact MarkedStrip.strip_transport a b f (H.sail ⟦p⟧) P Q m M.B M'.B (B 0) (B 1)
      ha hb hc he path
  · rw [Coeff.pull_toArithmeticSystem, rT]
    exact C.analytic a b A p (fun _ => 0) continuous_const (fun _ => by simp [h₀]) hA hB

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
