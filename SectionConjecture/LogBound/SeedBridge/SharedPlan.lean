import SectionConjecture.LogBound.SeedBridge.CommonTests
import SectionConjecture.LogBound.SeedBridge.JointPlan
import SectionConjecture.LogBound.PeriodFlags.DetectorClosure

/-!
# Ordinary generation on the same parent as the marked returns

For #2721, trperiod 1129–1157. Choose the Kummer sectors and the
tests on the curve desk before fixing either order of the jet.
Every sufficiently late principal refinement carries the central
calculation and the presentation of the live table. This lets us
impose the jet chart on the very same refinement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K}
    {n : FI} {Y : Panel 2 D n} {B : Matrix n Unit ℚ} {A : Matrix n Unit D.A}
    {h : ℕ} {V : Fin h → Panel 2 D (Fin 2)}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}

/-- Retain the tests and sectors supplied by `joint_sector_tests`. In
particular the desk, its evaluation and the passes of the pulled panels
do not change as the orders vary. -/
theorem shared_plan_of_tests (curve : DetectedBox (n := n) Y B A)
    (z : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K) :
    let d := (⟨D, principal.self D⟩ : Subtype (principal D))
    let N : Generators d :=
        Listed D curve.system (.id D) (fun j => (z j).system) (fun _ => .id D)
    ∀ tests : Tests N, SharedReturns N curve.system (.id D) →
      SharedReturns N curve.system (.id D) ∧
        ∀ (T : FlagData K h) (a R : ℕ) (U : Panel 2 D (PeriodFlags.Ix h a R)),
          Built Y V U → U.matrix D.val = conn T a R →
          ∀ᶠ E : Subtype (principal D) in atTop,
            ∃ (i : d ≤ E) (s : LivePlan (admissible d tests.selection) E),
              Nonempty (CentralPlan (admissible d tests.selection) E
                ((⟨d, U⟩ : Object (principal D) (PeriodFlags.Ix h a R)).atDesk i) (flag T a R) s) ∧
              ∃ (r : ℕ) (π : MvPolynomial (Fin r) ℚ →+* E.1.A) (onto : Function.Surjective π),
                (s.table π onto).Exhibits s.plan := by
  intro d N tests share
  refine ⟨share, ?_⟩
  intro T a R U built matrix
  have spread := joint_plan (D := D) (n := n) (a := a) (R := R)
    curve z field T U built matrix tests (detectorClosure_of_panelView _)
  unfold Spreads at spread
  filter_upwards [spread] with E ev
  obtain ⟨i, s, central⟩ := ev
  exact ⟨i, s, central, s.presentation⟩

/-- The same named generators and parent pass give the returns for
every order and every occurrence in the live plan. -/
theorem shared_plan (curve : DetectedBox (n := n) Y B A)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (growth : ∀ j, Coefficients.Moderate (V j).P)
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K) :
    ∃ z : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j),
      let d := (⟨D, principal.self D⟩ : Subtype (principal D))
      let N : Generators d :=
        Listed D curve.system (.id D) (fun j => (z j).system) (fun _ => .id D)
      ∃ tests : Tests N, SharedReturns N curve.system (.id D) ∧
        ∀ (T : FlagData K h) (a R : ℕ) (U : Panel 2 D (PeriodFlags.Ix h a R)),
          Built Y V U → U.matrix D.val = conn T a R →
          ∀ᶠ E : Subtype (principal D) in atTop,
            ∃ (i : d ≤ E) (s : LivePlan (admissible d tests.selection) E),
              Nonempty (CentralPlan (admissible d tests.selection) E
                ((⟨d, U⟩ : Object (principal D) (PeriodFlags.Ix h a R)).atDesk i) (flag T a R) s) ∧
              ∃ (r : ℕ) (π : MvPolynomial (Fin r) ℚ →+* E.1.A) (onto : Function.Surjective π),
                (s.table π onto).Exhibits s.plan := by
  obtain ⟨z, _, tests⟩ := shared_tests (D := D) (m := n) (n := FI.of (Fin 2))
    curve logs growth
  obtain ⟨⟨tests⟩, share⟩ := tests
  exact ⟨z, tests, shared_plan_of_tests (D := D) (n := n) curve z field tests share⟩

end SectionConjecture.LogBound.SeedBridge
