import SectionConjecture.LogBound.JointPlan.Centres.Effects

/-!
# The two times and the Lie constants of a pair of locations

Trperiod 950–969, trrank 66–92 and pocode 72–84. The common
calculation uses the embedded arithmetic time. The arc uses its
sampled nonzero time. Given the logarithm jets for the formal
displacement at that sample, restore the constant of each Lie
entry on both sides of the logarithm identity. The displacement
series themselves stay fixed throughout this calculation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.Location

noncomputable section

open Equations.Jet

variable {h d R : ℕ} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} (p : Location A false) (q : Location A true)
    (c : A.jets.pointVariables.α → ℂ)

/-- The ordinary point and the horizontal logarithms of the common
calculation are independent of the arc point and the time variable. -/
def commonAtTime (θ : ℂ) (hθ : θ ≠ 0) : Location A false where
  theta := θ
  theta_ne := hθ
  arcPoint := c
  log := p.log
  inversePeriods := p.inversePeriods
  inputScale := p.inputScale
  inputScale_ne := p.inputScale_ne
  graphlog h := by contradiction

/-- Restore the value of Z at the arc point. Its scalar slot stores
1 + Z, and the same scalar is added to every truncation. -/
def restoreLog (i : Fin R) (j : Fin h) : Ambient.Space ℂ (Fin h) (i.val + 1) :=
  q.log i j + algebraMap ℂ _ (c (A.jets.torusAndLie (.inr j)) - 1)

variable (h₀ : ∀ j, q.arcPoint (A.jets.torusAndLie (.inr j)) = 1)

include h₀ in
/-- The endpoint embedding only uses displacement variables. Restoring
the constants therefore preserves the entire logarithm minus Lie jet,
even before projection onto the time axis. -/
theorem restoreLog_sub_lie (i : Fin R) (j : Fin h) :
    let L := RelativeLog.ofCoordinates A.jets.torusAndLie c (q.restoreLog c i) q.inversePeriods
    let L₀ := RelativeLog.ofCoordinates A.jets.torusAndLie q.arcPoint (q.log i) q.inversePeriods
    L.endpoint (L.log j) - L.lie j = L₀.endpoint (L₀.log j) - L₀.lie j := by
  let L₀ := RelativeLog.ofCoordinates A.jets.torusAndLie q.arcPoint (q.log i) q.inversePeriods
  let k := A.jets.torusAndLie (.inr j)
  have he : Ambient.coord (i.val + 1) c k - 1 =
      L₀.lie j + algebraMap ℂ _ (c k - 1) := by
    change _ = (Ambient.coord (i.val + 1) q.arcPoint k - 1) + _
    have hk : q.arcPoint k = 1 := h₀ j
    rw [Ambient.coord, Ambient.coord, hk, map_one, add_sub_cancel_right,
      map_sub, map_one, add_sub_assoc]
  change L₀.endpoint (q.log i j + algebraMap ℂ _ (c k - 1)) -
    (Ambient.coord (i.val + 1) c k - 1) = L₀.endpoint (q.log i j) - L₀.lie j
  rw [he, map_add, L₀.endpoint.commutes, add_sub_add_right_eq_sub]

/-- Read the supplied displacement jets at the actual sampled point
and time, with the same order, cycle basis and input scalings. -/
def arcAtTime (t : ℂ) (ht : t ≠ 0) : Location A true where
  theta := t
  theta_ne := ht
  arcPoint := c
  log := q.restoreLog c
  inversePeriods := q.inversePeriods
  inputScale := q.inputScale
  inputScale_ne := q.inputScale_ne
  graphlog _ i j := by
    apply sub_eq_zero.mp
    rw [← map_sub, q.restoreLog_sub_lie c h₀ i j, map_sub, sub_eq_zero]
    exact q.graphlog rfl i j

/-- In particular, the input to the relative polynomial in the
point jet algebra is unchanged. -/
theorem arcAtTime_argument (t : ℂ) (ht : t ≠ 0) (i : Fin R) :
    ((q.arcAtTime c h₀ t ht).relative i).argument = (q.relative i).argument := by
  funext j
  unfold RelativeLog.argument
  refine Finset.sum_congr rfl fun k _ => ?_
  exact congrArg (q.inversePeriods j k • ·) (q.restoreLog_sub_lie c h₀ i k)

include h₀ in
/-- Transport a matched pair to distinct time centres. The common
point is still the embedded ordinary point. Only the constant in
the arc logarithm is changed, uniformly over all Taylor orders. -/
theorem recenter_pair (hs : p.inputScale = q.inputScale)
    (θ t : ℂ) (hθ : θ ≠ 0) (ht : t ≠ 0) :
    ∃ (p' : Location A false) (q' : Location A true),
      p'.inputScale = q'.inputScale ∧ p'.inputScale = p.inputScale ∧
      q'.inputScale = q.inputScale ∧ p'.theta = θ ∧ q'.theta = t ∧
      p'.arcPoint = c ∧ q'.arcPoint = c ∧ p'.point = A.jets.common ∧ q'.point = c ∧
      p'.inversePeriods = p.inversePeriods ∧ q'.inversePeriods = q.inversePeriods ∧
      p'.log = p.log ∧ ∀ i j, q'.log i j =
        q.log i j + algebraMap ℂ _ (c (A.jets.torusAndLie (.inr j)) - 1) :=
  ⟨p.commonAtTime c θ hθ, q.arcAtTime c h₀ t ht, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.Location
