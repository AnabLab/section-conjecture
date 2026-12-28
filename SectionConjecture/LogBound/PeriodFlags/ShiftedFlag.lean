import SectionConjecture.LogBound.PeriodFlags.DetectorClosure
import SectionConjecture.LogBound.SeedBridge.JointPlan

/-!
# Ordinary generation for the Tate-shifted jet flag

The carrier supplied to generation is the actual panel of the central
diagram, in the monomial coordinates of (14.4). Tensoring by the constant
Tate line leaves the connection unchanged. The flag at step k is the
ordinary relative flag at step k − R.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

variable {K : Type} [Field K] [CharZero K] {h : ℕ}

/-- The relative flag after tensoring with the Tate line of Hodge degree R. -/
def shiftedFlag (T : FlagData K h) (d R : ℕ) : ModuleFlag K (Ix h d R) :=
  (flag T d R).shift (R : ℤ)

theorem shiftedFlag_apply (T : FlagData K h) (d R : ℕ) (k : ℤ) :
    shiftedFlag T d R k = flag T d R (k - R) := rfl

theorem shiftedFlag_good (T : FlagData K h) (d R : ℕ) : (shiftedFlag T d R).Good where
  anti := fun _ _ le => (flag_good T d R).anti (sub_le_sub_right le (R : ℤ))
  top := by
    obtain ⟨i, hi⟩ := (flag_good T d R).top
    exact ⟨i + R, by rw [shiftedFlag_apply, add_sub_cancel_right, hi]⟩
  bot := by
    obtain ⟨i, hi⟩ := (flag_good T d R).bot
    exact ⟨i + R, by rw [shiftedFlag_apply, add_sub_cancel_right, hi]⟩

theorem shiftedFlag_griff (T : FlagData K h) (d R : ℕ) (D : Derivation ℚ K K) :
    (shiftedFlag T d R).Griff (covK (conn T d R) D) := by
  intro k v hv
  rw [shiftedFlag_apply, sub_right_comm]
  exact flag_griff T d R D (k - R) v hv

variable {H : Hall} {C : FlagCategory K} {φ : H.A →+* K} {d R : ℕ}
    {I : Type} [DecidableEq I] [Fintype I] {Y : Panel 2 H I}
    {Z : Fin h → Panel 2 H (Fin 2)}

/-- Generate at the shifted degrees on the specified panel itself. -/
theorem shifted_generation (T : FlagData K h) (v : PanelView C φ)
    (rich : C.Rich) (tr : Algebra.trdeg ℚ K < Cardinal.aleph0)
    (curve : v.Detected Y) (units : ∀ j, v.Detected (Z j))
    (U : Panel 2 H (Ix h d R)) (built : Built Y Z U) (matrix : U.matrix φ = conn T d R) :
    C.CR (v.obj U) (shiftedFlag T d R) := by
  obtain ⟨_, F, hF, hc, pin⟩ := detectorClosure_of_panelView v Y Z U curve units built
  rw [← hF]
  refine FlagCategory.generates C rich tr F pin _ (shiftedFlag_good T d R) ?_
  rw [hc, matrix]
  exact shiftedFlag_griff T d R

end SectionConjecture.LogBound.PeriodFlags

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {d : Subtype (principal D₀)} {N : Generators d} (B : Tests N)
    {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f)
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)

include x hK in
/-- The shifted central calculation on each sufficiently late refinement. -/
theorem Tests.shifted_jet_plan {h a R : ℕ} {I : Type} [DecidableEq I] [Fintype I]
    {Y : Panel 2 d.1 I} {Z : Fin h → Panel 2 d.1 (Fin 2)}
    (T : FlagData K h)
    (curve : ((admissible.model d B.selection).view d).Detected Y)
    (units : ∀ j, ((admissible.model d B.selection).view d).Detected (Z j))
    (U : Panel 2 d.1 (PeriodFlags.Ix h a R))
    (built : Built Y Z U) (matrix : U.matrix d.1.val = conn T a R) :
    Spreads (admissible d B.selection) ⟨d, U⟩ (shiftedFlag T a R) := by
  let M := admissible.model d B.selection
  have rich := B.rich x 0 M hK
  have gen := shifted_generation T (M.view d) rich (desk_trdeg D₀) curve units U built matrix
  exact M.spreads (admissible.stable d B.selection) gen

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K}
    {n : FI} {Y : Panel 2 D n} {B : Matrix n Unit ℚ} {A : Matrix n Unit D.A}
    {h a R : ℕ} {V : Fin h → Panel 2 D (Fin 2)}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}

/-- The curve and the same list of Kummer boxes supply the shifted plan
with the very tests selected for the common returns. -/
theorem shifted_joint_plan (curve : DetectedBox (n := n) Y B A)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K)
    (T : FlagData K h) (U : Panel 2 D (PeriodFlags.Ix h a R))
    (built : Built Y V U) (matrix : U.matrix D.val = conn T a R) :
    let d := (⟨D, principal.self D⟩ : Subtype (principal D))
    let N : Generators d :=
      Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
    ∀ tests : Tests N, Spreads (admissible d tests.selection) ⟨d, U⟩ (shiftedFlag T a R) := by
  intro d N tests
  have : HodgeMetric.Rules := HodgeMetric.rules
  have mem : N curve.system (.id D) := Listed.curve
  refine tests.shifted_jet_plan mem field T ?_ ?_ U built matrix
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
