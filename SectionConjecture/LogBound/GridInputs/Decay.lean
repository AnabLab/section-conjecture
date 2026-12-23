import SectionConjecture.LogBound.ScheduleFields.Late
import SectionConjecture.LogBound.Clipping.Diamonds

/-!
# Starting and transferring the rank-two estimate

[A, §§G–H] as used for the grid in §23.8. At the initial
state the compact set is a singleton. For a single move we use
the pre-existing leakage bound with tolerance twice the one in
the recentering system, allowing for the factor two in its tab.
-/

namespace SectionConjecture.LogBound.GridInputs

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open CuspComparison SurfaceMetric Vec
open SweepEstimates
open HodgeBounds HodgeBounds.ShearCalibration
open HodgeBounds.AnnularComparison

open Schanuel Schanuel.Presentation Schanuel.Circuit
open SurfaceEnergy.JetCost Schanuel.ShiftedLattice
open Lift
open scoped UpperHalfPlane Alphabet

open Arena

local instance : Arena.Facts := Arena.Facts.holds
local instance : Rebate := Rebate.holds
attribute [local instance] clipTail clipMassTail

/-- The initial cap only depends on the interval and the prescribed
width bound. The same cap works for every requested decay error. -/
theorem initial : InitialBoundLaw := by
  intro digit space t R
  let D := max (2 * R) 1
  let H := max R 0 + t.width + 1
  have hp : 0 < H := by
    unfold H
    linarith [le_max_right R 0, t.width_nonneg]
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨40 * H * √D, by positivity, fun e he => ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk F _ _ _ hF
  subst k
  intro X _ _ hw J hJ hr x hx p
  have hcap : Arena.Caps 0 H (F.A.shift x (J - t.l)) :=
    (debut_caps hJ hx).mono le_rfl (by unfold H; linarith [le_max_left R 0])
  let w := debut p.G t J x
  have hc : p.G.ShearControl w 0 H :=
    ⟨p.G.record_lower le_rfl hcap, p.G.record_upper hcap⟩
  have hwd : width X ≤ D * Real.log F.k :=
    hw.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.log_pos hk).le)
  filter_upwards [Visor.compactTail hk p hd.le hp.le hwd (isCompact_singleton (x := w))
    (by simpa only [Set.mem_singleton_iff, forall_eq] using hc) he] with c h
  have h' := h w (Set.mem_singleton w)
  rw [Visor.floorState, ThermalInput.sheet, F.flask_zero] at h'
  exact h'

/-- A tab bound at tolerance δ gives a receipt for the transported
shells at tolerance 2δ. The choice of δ is uniform in the scale,
the registers, the cover, and the two auxiliary states. -/
theorem edge : EdgeTransferLaw := by
  intro digit space D
  filter_upwards [eventually_ge_atTop (D + 1)] with D' hd
  intro e he
  obtain ⟨M, hM, pay⟩ := Rebate.refund D D'
  let δ := min e (e / (2 * M))
  have hδ : 0 < δ := by unfold δ; positivity
  have hdM : M * (2 * δ) ≤ e := by
    have := (le_div_iff₀ (by positivity : 0 < 2 * M)).mp (min_le_right e (e / (2 * M)))
    unfold δ
    linarith
  refine ⟨δ, hδ, min_le_left .., ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk F _ _ _ hF
  subst k
  intro η hη hηδ X Y _ _ U p cof _ _ R τ a b Ed n m hm small A hA x y fee
  have sc : Lift.Scale F := ⟨hk, ThermalInput.MatchedTemperature.charge⟩
  have tw := ScheduleFields.separated hd hk
    (show Straits U (R.b a) (R.b b) D F.k from ⟨Ed.ball_left, Ed.ball_right, Ed.sep⟩)
  have v := pay.pay sc hη (Rebate.beats_tuned sc hη n) cof (r := R) (x := a) (y := b)
    Ed tw hm small (X := JointRegisters F X Y n)
    (ρ := fun γ => ShearCalibration.twin F n (τ γ)) (A := A) hA
  have h := v.bound AuxiliaryCompletion.hosted x.ample_cell y.ample_cell
    (f := fun γ => run (penNib F n (τ γ)) x) (g := fun γ => run (penNib F n (τ γ)) y)
    (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, _, _, amp⟩ := SurfaceEnergy.JetCost.Amplification.holds
  refine ⟨ample_shell (amp _) x.ample_cell _, ample_shell (amp _) y.ample_cell _, v.easy, ?_⟩
  apply le_trans (h.use (δ := 2 * δ) (by linarith) (fee.trans_eq ?_))
  · exact mul_le_mul_of_nonneg_right hdM (div_nonneg (signal_pos hk n).le (by positivity))
  · ring

end
end SectionConjecture.LogBound.GridInputs
