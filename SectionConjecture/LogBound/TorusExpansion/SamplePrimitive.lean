import SectionConjecture.LogBound.JointPlan.Centres.ArcPrimitive
import SectionConjecture.LogBound.TorusExpansion.BranchSamples

/-!
# Restoring the sampled logarithm of the retained row

The sampled logarithm is centered. The actual constant in the Lie
slot is the point entry minus one. Restoring it gives the expansion
used by the relative rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved.Sample

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries
open PeriodFlags JointPlan.Centres TorusExpansion.ComplexGraph

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

variable {h R : ℕ} {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V} (b : Sample slots)

def restored (l : Fin h) : MvPowerSeries (Fin h) ℂ :=
  b.log l + C (b.point (slots (.inr l)) - 1)

theorem restored_zero (l : Fin h) :
    constantCoeff (b.restored l) = b.point (slots (.inr l)) - 1 := by
  rw [restored, map_add, b.log_zero, constantCoeff_C, zero_add]

theorem restored_partial (j l : Fin h) :
    jetPartial j (b.restored l) = jetPartial j (b.log l) := by
  change pderiv j (b.log l + C _) = pderiv j (b.log l)
  rw [map_add, pderiv_C, add_zero]

/-- The final two conclusions of `ArcSource.LogOn.marked_samples` recover
the unsubtracted Taylor expansion at the actual endpoint. -/
theorem restored_series (δ : V → PowerSeries ℂ)
    (F : Fin h → MvPowerSeries (Fin h) ℂ) (t : Unit → ℂ)
    (hl : b.log = shiftedLog δ slots F t)
    (hp : ∀ l, b.point (slots (.inr l)) - 1 = value δ t (slots (.inr l))) (l : Fin h) :
    b.restored l = w∞.seriesAt (w∞.sum (F l)) (fun i => value δ t (slots (.inl i))) := by
  rw [restored, hl, shiftedLog, hp, sub_add_cancel]

theorem restored_jet (i : Fin R) (l : Fin h) :
    logJet i (b.restored l) = logJet i (b.log l) +
      algebraMap ℂ _ (b.point (slots (.inr l)) - 1) := by
  rw [logJet_restore i _ (b.restored_zero l), b.restored_zero, restored, add_sub_cancel_right]

/-- A prescribed primitive agrees with the sampled branch as soon as
its constant and the differential of the branch agree. -/
theorem eq_restored (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ω j l)
    (hc : ∀ l, constantCoeff (Z l) = b.point (slots (.inr l)) - 1)
    (hb : ∀ j l, jetPartial j (b.log l) = ω j l) : Z = b.restored := by
  funext l
  apply pderiv.ext
  · intro j
    exact (hZ j l).trans ((hb j l).symm.trans (b.restored_partial j l).symm)
  · exact (hc l).trans (b.restored_zero l).symm

/-- The orientation of the `jets` hypothesis in `JetChart.expansion_flags`.
The last hypothesis is the arc readout of `LiftChart.Branches.Realized`. -/
theorem primitive_jets (Z : Fin h → MvPowerSeries (Fin h) ℂ)
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (hZ : ∀ j l, jetPartial j (Z l) = ω j l)
    (hc : ∀ l, constantCoeff (Z l) = b.point (slots (.inr l)) - 1)
    (hb : ∀ j l, jetPartial j (b.log l) = ω j l)
    {d : ℕ} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R} {A : HodgeData S H}
    (q : Location A true) (hq : ∀ i l, q.log i l = logJet i (b.log l) +
      algebraMap ℂ _ (b.point (slots (.inr l)) - 1)) :
    ∀ i l, logJet i (Z l) = q.log i l := by
  rw [b.eq_restored Z ω hZ hc hb]
  exact fun i l => (b.restored_jet i l).trans (hq i l).symm

theorem arcVelocity :
    ArcVelocity slots b.delta (fun j l => jetPartial j (b.log l)) := by
  refine (arc_graph_iff slots b.delta b.delta_zero b.log _ (fun _ _ => rfl)).mp ?_
  intro l
  rw [b.log_zero, map_zero, sub_zero, b.graph]

/-- To use a different primitive with the same displacement, equality
of the differential entries after arc substitution suffices. -/
theorem arcVelocity_of_subst (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (e : ∀ j l, subst (fun k => b.delta (slots (.inl k))) (ω j l) =
      subst (fun k => b.delta (slots (.inl k))) (jetPartial j (b.log l))) :
    ArcVelocity slots b.delta ω := by
  intro l
  refine Eq.trans ?_ (b.arcVelocity l)
  exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (e j l)

end SectionConjecture.LogBound.TorusSamples.Reserved.Sample
