import SectionConjecture.LogBound.Realization.Schedule

/-!
# Simultaneous preparation from arithmetic and geometric data

Sections 16 and 23, Theorem 19.1 (`thm:pair5`) and erratum A-1.
Fix all the private rotations on the experiments, before choosing
the outcomes. The square-root relabelling preserves each actual
outcome, cloud sequence, and rotation.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
variable {x : Scales.Rounded K α W} {F : Bands} {ε δ : ℝ} {p h d R t : ℕ} [Fact p.Prime]

/-- The arithmetic list at each scale and depth, together with
its private translation. The moment estimates are separate. -/
structure Experiments (band : Scales.Band) (x : Scales.Rounded K α W) where
  s : Survey
  range_eq : s.band = band
  scale_eq : s.scale = x.k
  angle : ∀ i j, Rotation (s.test i j)

namespace Experiments

variable (B : Experiments band x)

/-- The rotation already set at the scale before reindexing. -/
def retained (r : B.s.Schedule) (j : ℕ) : Rotation ((Register.schedule r x).experiment j) :=
  B.angle (r.index (j + 2)) (r.depth (j + 2))

/-- After the outcomes are fixed, the two calculations are on
one calibration and admissible mode. -/
def Realizes (p : ℕ) [Fact p.Prime] (F : Bands) (ε : ℝ) (h d R t : ℕ) (δ : ℝ) : Prop :=
  ∀ r : B.s.Schedule, ∃ b : Fields (Register.schedule r x),
    ∀ A : b.E.calibration.Amplitudes,
      (∀ᶠ i in b.L.toFilter,
        Calibration.Usable (r := Register.schedule r x) b.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained r x).k i))
        b.L.toFilter atTop →
      Nonempty (Calculations p (Register.schedule r x) (B.retained r) F ε h d R t
        (Register.retained r x).k (Register.retained r x).depth δ A)

/-- Obtain the finite preparation with constants set by the fixed
lists, before selecting the time and the approximation precision. -/
theorem prepare (est : B.s.Estimates) (hε : 0 < ε)
    (hcalc : B.Realizes p F ε h d R t δ) :
    Nonempty (Preparation p band x h d R t (F.common.levels ε) F.exponent δ) := by
  refine ⟨B.s, B.range_eq, B.scale_eq, est, fun r => ?_⟩
  obtain ⟨b, hb⟩ := hcalc r
  exact b.measurements (a := B.retained r) hε (Register.retained r x).increasing
    (Register.retained r x).grows (fun n => (Register.scales r x B.scale_eq n).2) hb

end Experiments

end
end SectionConjecture.LogBound.Realization
