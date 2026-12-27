import SectionConjecture.LogBound.SeedBridge.JointTests
import SectionConjecture.LogBound.SeedEstimates.LiveJet

/-!
# Live plan for the detected curve and its actual list of coordinates

For #2721. Use the curve and Kummer boxes on the common desk with their
given injections. The same tests apply to all orders, both here and in
the subsequent construction of the prescribed transports.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K}
    {n : FI} {Y : Panel 2 D n} {B : Matrix n Unit ℚ} {A : Matrix n Unit D.A}
    {h a R : ℕ} {V : Fin h → Panel 2 D (Fin 2)}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}

/-- The detected systems can be used in their given coordinates. Neither
the recipe nor the realization of a given generator needs a new pass. -/
theorem joint_plan (curve : DetectedBox (n := n) Y B A)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K)
    (T : FlagData K h) (U : Panel 2 D (PeriodFlags.Ix h a R))
    (built : Built Y V U) (matrix : U.matrix D.val = conn T a R) :
    let d := (⟨D, principal.self D⟩ : Subtype (principal D))
    let N : Generators d :=
      Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
    ∀ tests : Tests N, DetectorClosure ((admissible.model d tests.selection).view d) →
      Spreads (admissible d tests.selection) ⟨d, U⟩ (flag T a R) := by
  intro d N tests close
  have : HodgeMetric.Rules := HodgeMetric.rules
  have mem : N curve.system (.id D) := Listed.curve
  refine tests.jet_plan mem field T close ?_ ?_ U built matrix
  · have hv := tests.detected mem field curve.unit curve.mono
    change ((admissible.model d tests.selection).view d).Detected (Y.pull (.id D)) at hv
    exact (congrArg (fun P : Panel 2 D n =>
      ((admissible.model d tests.selection).view d).Detected P) Y.pull_id).mp hv
  · intro j
    have mem' : N (logs j).system (.id D) := Listed.kummer j
    have hv := tests.detected mem' field (logs j).unit (logs j).mono
    change ((admissible.model d tests.selection).view d).Detected ((V j).pull (.id D)) at hv
    exact (congrArg (fun P : Panel 2 D (Fin 2) =>
      ((admissible.model d tests.selection).view d).Detected P) (V j).pull_id).mp hv

end SectionConjecture.LogBound.SeedBridge
