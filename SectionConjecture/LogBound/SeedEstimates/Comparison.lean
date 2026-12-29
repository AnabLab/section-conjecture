import SectionConjecture.LogBound.SeedEstimates.Loss
import SectionConjecture.LogBound.SeedEstimates.SeedBudgets
import SectionConjecture.LogBound.SeedEstimates.Slice
import SectionConjecture.LogBound.SeedEstimates.Resolution
import SectionConjecture.LogBound.CalibratedSides.Tests

/-!
# Per-wire comparison on a prepared register

Proof-SeedSquare §4. Use the calibration at fixed phases on the
same study as the lower trace and the external motion. Neither
the loops nor the disk witnesses have to be selected jointly.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit Filter VolumeComparison MeasureTheory
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport
open HodgeBounds.ShearCalibration AnnularComparison CalibratedSides
open scoped Grid Alphabet NNReal ENNReal

variable [OriginalSpaceLaws] [Arena.Facts] {k : ℝ} {a : ThermalData k}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {η : ℝ} {g : ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A}
    {J T A ε δ D H τ κ : ℝ} {L : ℕ} {temp : Therm}

omit [Arena.Facts] in
/-- With the Haar law the cost coefficient is 264. Choose the
calibration error before the mode fraction and the common cast. -/
theorem Budget.calibration (v : Budget ι N T J A ε) (ha : 0 ≤ A) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ 264 * (A + 1) * e ≤ v.τ ^ 2 := by
  have hp : 0 < 264 * (A + 1) := by positivity
  have ht := v.τpos
  refine ⟨min 1 (v.τ ^ 2 / (264 * (A + 1))), by positivity, min_le_left .., ?_⟩
  exact (le_div_iff₀' hp).mp (min_le_right ..)

local notation "study" => register ℓ σ g I song J T

local instance (z : B × Fin N) : AddCommGroup (study z).X :=
  inferInstanceAs (AddCommGroup (p.M ι z))

local instance (z : B × Fin N) : AddCommGroup (study z).L :=
  inferInstanceAs (AddCommGroup (Adapter.Lo (band ι p z)))

local instance (z : B × Fin N) : AddCommGroup (study z).H :=
  inferInstanceAs (AddCommGroup (Adapter.Hi (band ι p z)))

local instance (z : B × Fin N) : PeriodBounds.Alphabet (study z).L :=
  inferInstanceAs (PeriodBounds.Alphabet (Adapter.Lo (band ι p z)))

local instance (z : B × Fin N) : PeriodBounds.Alphabet (study z).H :=
  inferInstanceAs (PeriodBounds.Alphabet (Adapter.Hi (band ι p z)))

/-- The charge is uniform over the wires. At one angle the loop
and the calibrated gate must refer to the same averaging rule. -/
theorem register_tests (z : B × Fin N)
    (hJ : 0 ≤ J) (hT : T = temp.width) (hη : 0 < η)
    (hr : J ≤ H) (hw : width (p.M ι z) ≤ H * Real.log k)
    (ha : 0 ≤ A) (hm : max (J ^ 2) ((J + T) ^ 2) * H ≤ A ^ 2)
    (he : 0 < ε) (hu : ε ≤ 1) (tiny : 264 * (A+1) * ε ≤ τ ^ 2)
    (balance : Balance a.c.fuel temp L D H (ε/5) δ κ)
    (pairing : ∀ θ, ∃ q : AverageRule a.c.fuel κ (p.M ι z) (p.M ι z),
      Nonempty (Pair (study z) θ temp L D ε δ q) ∧
      ∀ᶠ b in I.season.L, Gate (study z) b.n θ ε δ q)
    (motion : Motion (study z))
    (sight : Adapter.volume (band ι p z) J T k ≠ 0 →
      ∃ w : (band ι p z).Signal,
        (∀ n, Transport.TensorBand.Track w a.c η n J (J+T) (vertex ℓ σ g I J T z n)) ∧
        Adapter.Sight (band ι p z) (k := k) η J T w (2 * (4 * (A+1) * ε))) :
    Tests (study z) I.season.L A τ := by
  have hk := one_lt_two.trans_le a.c.large
  have ht : 0 ≤ T := hT.symm ▸ temp.width_nonneg
  have hh := add_nonneg hJ ht
  refine tests_of_motion (K := 1) (δ := 4 * (A+1) * ε) hk hJ hh motion
    (.of_forall fun b => CalibratedSides.bound (s := study z) hk hJ hh hw ha hm b.n)
    (by positivity) ?_ ?_ ?_
  · norm_num
    linarith only [tiny]
  · intro θ
    obtain ⟨q, ⟨p⟩, gate⟩ := pairing θ
    exact CalibratedSides.upper (s := study z) hk hJ (congrArg (J + ·) hT) hr hw ha hm
      he hu balance p gate
  · refine .of_forall fun b => lower_of_sight hJ ht hη (by positivity) z b fun h => ?_
    obtain ⟨w, tr, si⟩ := sight h
    exact ⟨w, tr b.n, si⟩

end
end SectionConjecture.LogBound.SeedEstimates
