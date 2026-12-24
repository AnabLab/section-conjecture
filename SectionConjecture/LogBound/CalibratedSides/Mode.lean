import SectionConjecture.LogBound.CalibratedSides.Application
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceChartsProofs

/-!
# The two-sector register and the external partition

Section 21 and [M, K.3]. The error bound for the digit
partition is independent of the level.
-/

namespace SectionConjecture.LogBound.CalibratedSides

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation HodgeBounds HodgeBounds.DiagramBounds
open Filter
open scoped Alphabet Topology

/-- Both orientations and the full Fourier register. -/
abbrev modes (F : ThermalInput) (η : ℝ) (n : ℕ) : Reg F.ι :=
  (Reg.const F.ι Bool).prod (Reg.mkOf (fun i => Fin (Lift.tones F.k η n (F.B i))))

/-- Use the register itself in the calibration test. -/
theorem aligned (F : ThermalInput) (η : ℝ) (n : ℕ) :
    (modes F η n).safe F.C.mood = F.mode η n := rfl

/-- The defect of the digit partition is uniformly bounded
over all lengths of both bands. Each binary boundary incurs
at most one carry per coordinate. -/
theorem bytes [Digit] [CyclicCoordinates.Claims] {I : Type} [Finite I] (K : Region)
    {J : ℝ} (hj : 0 ≤ J) :
    carryCost (duetRack I K).partition J ≤
      2 * J * √((Nat.card (AllReal (fun _ : Unit => I)) : ℝ) * Real.log 2) := by
  let e := duetRack I K
  have hs : carrySet e.partition ⊆ carrySet (K.chop (AllReal (fun _ : Unit => I)) 0) := by
    rintro _ ⟨⟨x,y⟩, rfl⟩
    refine ⟨(e.flat x, e.flat y), ?_⟩
    dsimp
    rw [← map_add]
    rfl
  exact carryCost_le ((Set.ncard_le_ncard hs).trans
    (chop_bytes (AllReal (fun _ : Unit => I)) K)) hj

/-- At a fixed upper bound on the height, the digit charge
fits into any positive macro tolerance as soon as the scale
is large, simultaneously for every sector width. -/
theorem carry [Digit] (I : Type) [Finite I] {ε : ℝ} (he : 0 < ε) (D : ℝ) :
    ∀ᶠ k in atTop, ∀ K : Region, ∀ J, 0 ≤ J → J ≤ D →
      carryCost (duetRack I K).partition J ≤ ε * √(Real.log k) := by
  let _ := CyclicCoordinates.Claims.holds
  let C := √((Nat.card (AllReal (fun _ : Unit => I)) : ℝ) * Real.log 2)
  have ht := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop he
  filter_upwards [ht.eventually_ge_atTop (2 * D * C)] with k hk K J hp hu
  exact (bytes (I := I) K hp).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (Real.sqrt_nonneg _)).trans hk)

end
end SectionConjecture.LogBound.CalibratedSides
