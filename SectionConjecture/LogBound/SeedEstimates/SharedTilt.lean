import SectionConjecture.LogBound.PeriodFlags.ShiftedFlag
import SectionConjecture.LogBound.SeedEstimates.TiltIssued

/-!
# The issued display of the shifted moving panel on the common desk

Start with the common list of generators and its shared returns. Prepare
the restriction at the late desk, then issue the cold plan in the very
same integral coordinates. Its ring presentation works for both plans.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter
open SeedCategory FormalFlags FlagInterpolation

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K}
    {n : FI} {Y : Panel 2 D n} {B : Matrix n Unit ℚ} {A : Matrix n Unit D.A}
    {h a R : ℕ} {V : Fin h → Panel 2 D (Fin 2)}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}
    {P Q : Panel 2 D (Unit ⊕ Fin h)}
    {f : Fin h → D.Aˣ} {L : Fin h → C(D.Mark, ℂ)}
    {hL : ∀ j w, Complex.exp (L j w) = D.eval w (f j)}
    {U : Panel 2 D (Request h a)} {W : Panel 2 D (Request h (R - 1))}

set_option maxHeartbeats 400000 in
/-- Keep the prepared marking, the two table presentations and the actual
issued windows at every sufficiently late principal refinement. -/
theorem shared_tilt_display (curve : DetectedBox (n := n) Y B A)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K)
    (T : FlagData K h)
    (built : Built Y V (tilt (jetSum (R := R) U W) R))
    (matrix : (tilt (jetSum (R := R) U W) R).matrix D.val = conn T a R)
    (hp : P.toArithmeticSystem.Integral)
    (hw : ∀ w k, (P.fiber w).W k = std (-AbelianPanel.relativeWeight) (-k))
    (hq : CommonBoundary hL Q) (hU : PolynomialPower P a U) (hW : PolynomialPower Q (R - 1) W) :
    let d := (⟨D, principal.self D⟩ : Subtype (principal D))
    let N : Generators d :=
      Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
    ∀ tests : Tests N, SharedReturns N curve.system (.id D) → ∀ frame : FrameData T a R,
      ∀ᶠ E : Subtype (principal D) in atTop,
        ∃ (i : d ≤ E) (s : LivePlan (admissible d tests.selection) E)
          (p : CentralPlan (admissible d tests.selection) E
            ((tilt (jetSum (R := R) U W) R).pull (Desk.arrow (show D ≤ E.1 from i)))
            (shiftedFlag T a R) s)
          (c : PreparedTilt p) (k : ℕ) (π : MvPolynomial (Fin k) ℚ →+* E.1.A)
          (onto : Function.Surjective π),
          Nonempty (JetChart frame E.1) ∧ (s.table π onto).Exhibits s.plan ∧
          (c.cols.cold.live.table π onto).Exhibits c.cols.cold.live.plan ∧
          ∀ t : Set E.1.A, t.Finite →
            LivePlan.IdentityDisplay.{z,v,v'} (B := tests) (Z := curve.system)
              c.cols.cold.live π onto c.wt
              ((Pass.id D).comp (Desk.arrow (show D ≤ E.1 from i))) t := by
  intro d N tests share frame
  have spread := shifted_joint_plan (D := D) (n := n) (a := a) (R := R)
    curve logs field T (tilt (jetSum (R := R) U W) R) built matrix tests
  unfold Spreads at spread
  filter_upwards [spread, JetChart.eventually (D₀ := D) field frame] with E ev chart
  obtain ⟨i, s, ⟨p⟩⟩ := ev
  let r := Desk.arrow (show D ≤ E.1 from i)
  change CentralPlan (admissible d tests.selection) E
    ((tilt (jetSum (R := R) U W) R).pull r) (shiftedFlag T a R) s at p
  obtain ⟨c⟩ := p.prepare_tilt (hp.pull r) hw hq hU hW
  obtain ⟨k, π, onto, display⟩ := s.presentation
  exact ⟨i, s, p, c, k, π, onto, chart, display, c.cols.cold.live.exhibits π onto, fun t fin =>
    PreparedTilt.issued.{z,v,v'} (B := tests) c π onto curve.good share Hom.Principal.id i t fin⟩

end SectionConjecture.LogBound.SeedBridge
