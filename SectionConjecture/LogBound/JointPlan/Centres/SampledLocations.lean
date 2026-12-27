import SectionConjecture.LogBound.JointPlan.Centres.FormalLocations
import SectionConjecture.LogBound.JointPlan.Centres.RecenterLocations
import SectionConjecture.LogBound.Coding.ScalarArc

/-!
# The two locations at their actual times

Pocode 74–83, trperiod 946–969. The displacement variables are
centered at the complex sample. Apply the formal identity with
the Lie constants removed, and then put them back. Both locations
use exactly the scales of the small scalar columns.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet Coding.SmallColumns

noncomputable section

variable {h d R : ℕ} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R} (A : HodgeData S H)

/-- Scales at the actual input labels. Every point monomial is
cleared by the same integer, while time powers are left unchanged. -/
def HodgeData.scales (a : ℕ) (j : S.inputs.α) : ℂ :=
  scale a (A.jets.inputColumns j)

theorem HodgeData.scales_ne_zero {a : ℕ} (ha : 0 < a) (j : S.inputs.α) :
    A.scales a j ≠ 0 := Nat.cast_ne_zero.mpr (scale_pos ha _).ne'

/-- The common and shifted logarithm jets before restoring the
constant Z(t) of the arc. -/
def logJet (i : Fin R) (f : MvPowerSeries (Fin h) ℂ) :=
  Ambient.proj ℂ (Fin h) (i.val + 1) (f.truncTotal (i.val + 1))

/-- Work with a formal graph whose three displacements are centered
at the sample. The common branch is free. The arc branch restores
the actual Lie value at the sample, including in the constant jet. -/
theorem exists_sampled_locations
    {a : ℕ} (ha : 0 < a) {θ t : ℂ} (hθ : θ ≠ 0) (ht : t ≠ 0)
    (c : A.jets.pointVariables.α → ℂ)
    (log : Bool → Fin h → MvPowerSeries (Fin h) ℂ)
    (inv : Bool → Matrix (Fin h) (Fin h) ℂ)
    (hlog : ∀ j, MvPowerSeries.subst
      (fun k => A.jets.displacement (A.jets.torusAndLie (.inl k))) (log true j) =
      A.jets.displacement (A.jets.torusAndLie (.inr j))) :
    ∃ (p : Location A false) (q : Location A true),
      p.inputScale = q.inputScale ∧ p.inputScale = A.scales a ∧
      p.theta = θ ∧ q.theta = t ∧ p.point = A.jets.common ∧ q.point = c ∧
      p.inversePeriods = inv false ∧ q.inversePeriods = inv true ∧
      (∀ i j, p.log i j = logJet i (log false j)) ∧
      ∀ i j, q.log i j = logJet i (log true j) +
        algebraMap ℂ _ (c (A.jets.torusAndLie (.inr j)) - 1) := by
  obtain ⟨b, hs, hb⟩ := exists_formal_locations A θ hθ (fun _ => 1) log inv
    (A.scales a) (A.scales_ne_zero ha) (fun _ => rfl) hlog
  have hz (j) : (b true).arcPoint (A.jets.torusAndLie (.inr j)) = 1 :=
    congrFun (hb true).2.1 _
  obtain ⟨p, q, he, hp, _, hpθ, hqt, _, _, hpc, hqc, hpi, hqi, hpl, hql⟩ :=
    Location.recenter_pair (b false) (b true) c hz hs θ t hθ ht
  refine ⟨p, q, he, hp.trans (hb false).2.2.2.1, hpθ, hqt, hpc, hqc,
    hpi.trans (hb false).2.2.1, hqi.trans (hb true).2.2.1, ?_, ?_⟩
  · rw [hpl]
    exact (hb false).2.2.2.2
  · intro i j
    rw [hql, (hb true).2.2.2.2]
    rfl

end
end SectionConjecture.LogBound.JointPlan.Centres
