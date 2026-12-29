import SectionConjecture.LogBound.PlaneAnchor.LinkLift
import SectionConjecture.LogBound.PlaneAnchor.StripEndpoint
import SectionConjecture.LogBound.CurveAnchor.Residue

/-!
# The two lifts in the same logarithm

Use the plane patch on a whole turn and the Legendre expansion at the
same corrected logarithm. Retain the identifications of both corrections
with shifts of the given endpoint markings for transport along paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily CurveAnchor Matrix Filter Set
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H U J : Hall} {e : Edge H.A U.A} {s : H.Pt} {n : Type} [DecidableEq n] [Fintype n]
    {V : Panel 2 J n} {L : Panel 2 (line E).H Ix}
    {D : Coeff J n} {R : Coeff (line E).H Ix}
    {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ} {S : MarkedStrip V x w}
    {m : (I × I) × I → J.Mark} {W : Set (I × I)} {g : Pass U (line E).H}

/-- A lift on the given ray with the two actual changes of marking.
The last hypothesis consists of the regular limit and corrected expansion
from the Legendre comparison on the shared logarithm. -/
theorem lift_of_patch (F : LinkFrame n)
    (dP : D.P = V.P) (dT : D.toArithmeticSystem = V.toArithmeticSystem)
    (rP : R.P = L.P) (rT : R.toArithmeticSystem = L.toArithmeticSystem)
    (A : Legendre.Frame L) (C : Legendre.Coordinate e g) (h₀ : e.base C.u = 1)
    (hD : F.D.val = 1 + S.N) (hU : F.U.val = S.U x) (hL : F.L = A.T) (hV : F.V = A.A.C)
    (a : MarkedRay U e s.toRingHom) (f : Pass U J)
    (P : S.Patch m W) (hw : IsConnected W) (hm : ContinuousOn m (W ×ˢ univ))
    (overlap : MarkedStrip.ConstantChanges V) (hp : Continuous (fun u => (V.P u).val))
    (k : I) (near : ∀ᶠ i in 𝓝[>] (0 : I), (k, i) ∈ W)
    (hy : Tendsto (fun i => P.y ((k, i), 0)) (𝓝[>] (0 : I)) (𝓝 x))
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i,
      Follows J (f.sendLift _ _ ((cut a i hi).up (cut (turned a) i hi) (.refl _)))
        (fun j => m ((k, i), j)))
    (hz : ∀ᶠ i in 𝓝[>] (0 : I), P.z ((k, i), 0) = C.Z a 0 i)
    (shared : let z := C.Z a 0
      Tendsto (A.A.reg ∘ z) (𝓝[>] 0) (𝓝 A.A.C.val) ∧
      ∃ B : GL Ix ℚ, A.A.Changes a g (C.value a) 0 B ∧
        ∀ᶠ i in 𝓝[>] (0 : I),
          B.val.map (algebraMap ℚ ℂ) * (L.P (g.lift (a.lift i))).val =
            (1 + z i • A.A.N) * A.A.reg (z i)) :
    ∃ M : F.Lift (D.pull f) (R.pull g) a, M.z = C.Z a 0 ∧
      (∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
        V.shift (f.lift (a.lift i)) (S.mark (P.y ((k, i), 0)) (M.z i)) d = M.B) ∧
      A.A.Changes a g (C.value a) 0 M.C := by
  obtain ⟨B, T, ht, plane, left⟩ := P.inertia hw hm overlap hp a f k near hy path
  obtain ⟨lim, B', hchange, right⟩ := shared
  have hT : F.D = T := Units.ext (hD.trans ht.symm)
  have hN : (F.L.val - 1).map (algebraMap ℚ ℂ) = A.A.N := by
    rw [hL]
    exact A.complex_N
  have hbase : Complex.exp 0 = s (e.base C.u) := by simp [h₀]
  refine ⟨⟨B, B', C.Z a 0, fun i => S.U (P.y ((k, i), 0)), A.A.reg ∘ C.Z a 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, hchange⟩
  · filter_upwards [left, hz] with i hi he
    rw [Coeff.pull_P, dP, hD, add_sub_cancel_left, ← he]
    exact hi.2
  · filter_upwards [right] with i hi
    rw [Coeff.pull_P, rP, hN]
    exact hi
  · rw [hU]
    exact (S.limits hy).1
  · rw [hV]
    exact lim
  · rw [Coeff.pull_toArithmeticSystem, dT, hT]
    exact plane
  · rw [Coeff.pull_toArithmeticSystem, rT, hL]
    exact C.inertia a A hbase hchange
  · filter_upwards [left, hz] with i hi he
    rw [← he]
    exact hi.1

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
