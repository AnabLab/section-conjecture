import SectionConjecture.LogBound.WireBound.Offset
import SectionConjecture.LogBound.WireBound.Switch
import SectionConjecture.LogBound.WireBound.Tagged

/-!
# Finite exponential bound for a two-wire switch

[S], Proposition `prop:cloud-templates`, applied to the wire
inputs of (21.4). The unshifted wire cancels the full hub term.
The shifted wire contributes an error controlled by the squared
temperature difference times the logarithm of the register size.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]


/-- Exponential upper bound on the directed call at strike `s`. -/
def majorant (h C s : ℝ) := 4 * h * Real.exp ((C / (2 * h) - s) / (4 * h))

variable (X : Type) [Fintype X] [Nonempty X] [DecidableEq X]

/-- Two wires at the same finite hub, with their two different scores.
The first summand of the generator is the one with score `-s`. -/
theorem finite (B : ValuedVolumeData) {h a b C : ℝ} (hh : 0 < h)
    (ha : |a| ≤ h) (hb : |b| ≤ h) (hc : (a - b) ^ 2 * Real.log (Fintype.card X) ≤ C)
    (s : ℝ) : (hub X a b B.t (-s)).volₚ B ≤ majorant h C s := by
  let p := loc (B.side.sign * h) a
  let g := hub X a b B.t (-s)
  let m := g.portLayout
  let E := selector X a b B.t (-s) false
  let F := selector X a b B.t (-s) true
  let x := ThermalPrice.vec (dilationₚ B.t (-s) X * E)
  let y := ThermalPrice.vec ((1 : Matrix X X ℂ) * F)
  have heq : ThermalPrice.vec g.mat = x + y := by
    rw [show g.mat = _ from matrix X a b B.t (-s)]
    rfl
  have hne : x + y ≠ 0 := heq ▸ g.vec_ne
  have hd : 0 < dist p (wall b) := by
    rw [offset_dist]
    positivity
  have h₁ : B.price.ρ (m.scene p X) x ≤
      Real.exp (h * Real.log (Fintype.card X) + (C / (2 * h) - s)) := by
    refine (branch B hd (-s) (m := m) (E := E) (selector_cost X a b B.t (-s) false)).trans ?_
    apply Real.exp_le_exp.mpr
    have hw := mul_le_mul_of_nonneg_right (offset_le B.side hh a b)
      (Real.log_nonneg (show 1 ≤ (Fintype.card X : ℝ) by exact_mod_cast Fintype.card_pos))
    have hc' := div_le_div_of_nonneg_right hc (show 0 ≤ 2 * h by positivity)
    rw [add_mul, div_mul_eq_mul_div] at hw
    linarith
  have h₂ : B.price.ρ (m.scene p X) y ≤ Real.exp (h * Real.log (Fintype.card X)) := by
    have hd' : 0 < dist p (wall a) := (self_dist B.side hh a).symm ▸ hh
    have k := branch B hd' 0 (m := m) (E := F) (selector_cost X a b B.t (-s) true)
    rw [dilation_zeroₚ, zero_add, self_dist B.side hh] at k
    exact k
  have hm : m.rad ≤ h := (radius X a b B.t (-s)).trans (max_le hb ha)
  have k := switch (b := B) (Finset.insert_nonempty ..) (m.scene_supp p X)
    (by positivity) (width_le B.side hh ha hm) hne h₁ h₂
  rw [add_sub_cancel_left] at k
  apply (g.vol_le_offsetₚ B h a).trans
  rw [Gen.offsetₚ, heq]
  exact k

end
end SectionConjecture.LogBound.WireBound
