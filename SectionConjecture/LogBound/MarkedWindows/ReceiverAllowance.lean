import SectionConjecture.LogBound.MarkedWindows.RelativeSteps
import SectionConjecture.LogBound.WireDecay.Composite
import SectionConjecture.LogBound.EndpointFlags.ScalarRun

/-!
# Receiver cost of the ordered scalar steps

Trwindow 314–358. Compute the left gate used by `LeafRows.calculation`
before the reset. Both branches pay the ordered scalar steps. On the
arc the moving change is a permutation, and the two final corrections
are collected in both directions with integral coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel.Presentation
open PadicSchanuel LocalWeights LocalWeights.UltrametricAbsoluteValue
open Matrix TorusCovariance Filter
open scoped Classical Kronecker

namespace OrderedBounds

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
    {z : ι → ℝ}

/-- Preserve an explicit allowance for both directions of the installed gate. -/
theorem install_within (S : Reg ι) (A : ∀ i, GL (R i) ℂ)
    (h : ∀ i, Bound (A i) (z i)) (hf : Fits W z) {c : ℝ}
    (hc : ∀ᶠ i in W.U, W.t i * z i ≤ c) :
    WireDecay.Within (install S A h hf) c := by
  have he : ∀ᶠ i in W.U, Real.exp (z i) ≤ Real.exp (c / W.t i) :=
    hc.mono fun i hi => Real.exp_le_exp.mpr ((le_div_iff₀' (W.t_pos i)).mpr hi)
  exact ⟨he.mono fun i hi => (((h i).1.mono hi).kronecker_one (Z := S i)).2,
    he.mono fun i hi => (((h i).2.mono hi).kronecker_one (Z := S i)).2⟩

end OrderedBounds

namespace TerminalFrames.Sweep

open Polylogarithm
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}
  {ι : Type} {L : Reg ι} {W : ValuedEnvironment ι} (a : Sweep c i k L)

/-- Collection bounds the actual correction and its inverse at zero cost. -/
theorem gateOf_within (U : ∀ j, (Matrix (L j × a.modes j) (L j × a.modes j) ℂ)ˣ)
    (hU : a.Collects W fun j => (U j).val) (hU' : a.Collects W fun j => (U j).inv) :
    WireDecay.Within (a.gateOf U hU hU') 0 :=
  ⟨(decomposes_of_collected _ (a.empty W) hU).bound,
    (decomposes_of_collected _ (a.empty W) hU').bound⟩

end TerminalFrames.Sweep

namespace EndpointFlags

open MarkedWires
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    {ι : Type} {W : ValuedEnvironment ι}

/-- Work on the original row, before the position register is appended. -/
theorem Cloud.rel_cost_le (a : Cloud b K C i ι) {c : ℝ}
    (h : ∀ᶠ k in W.U, W.t k * a.cost k ≤ c) :
    ∀ᶠ k in W.U, W.t k * a.relCost k ≤ 5 / 3 * c := by
  filter_upwards [h] with k hk
  change W.t k * OrderedBounds.total (a.data k).steps ≤ c at hk
  change W.t k * OrderedBounds.relTotal (a.data k).steps ≤ 5 / 3 * c
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 5 / 3))
  exact le_of_eq (by
    linear_combination (W.t k / 3) * OrderedBounds.relTotal_eq (a.data k).steps)

namespace ScalarRun
variable (a : ℕ → ScalarRun b K C i) (τ : ℕ → ℕ) (l : ℕ) (first second : ℕ → ℕ+)

/-- Retain the cost in cloud units for use at the common receiver. -/
theorem cost_le {W : ValuedEnvironment ℕ} {N : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ᶠ k in W.U, (a k).n ≤ N)
    (hd : ∀ᶠ k in W.U, ∀ j < (a k).n, W.t k * ((a k).D j : ℝ) ≤ A)
    (hc : ∀ᶠ k in W.U, ∀ j < (a k).n,
      OrderedBounds.size (((a k).x j).y ((a k).axis j))
        (((a k).x (j + 1)).y ((a k).axis j)) ≤ B) :
    ∀ᶠ k in W.U, W.t k * (cloud a τ l first second).cost k ≤ N * (3 * A * B) := by
  filter_upwards [hn, hd, hc] with k hkn hkd hkc
  rw [cloud_cost, Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ Finset.range (a k).n, (3 * A * B) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [charge, OrderedBounds.cost, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_left_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hkd j hj') (by norm_num : (0 : ℝ) ≤ 3)) hB)
      apply mul_le_mul_of_nonneg_left (hkc j hj')
      have := W.t_pos k
      positivity
    _ = ((a k).n : ℝ) * (3 * A * B) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (by positivity)

end ScalarRun
end EndpointFlags

namespace MarkedWindows
open MarkedWires EndpointFlags PhysicalWindows Schanuel.Pairing Schanuel.Circuit
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
  [OperatorBounds] {ι : Type} {β : ChargeScale ι} {s : ι → Side}
  {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

namespace Row

attribute [local instance] ne

variable (a : Row b K C i h d P (β.envₚ s p) X)


local notation "W₀" => β.envₚ s p

set_option maxHeartbeats 400000 in
/-- Uniform in the test. In particular neither Taylor correction adds to
the receiver allowance on H. -/
theorem leftGate_within
    (ha : ∀ᶠ k in (W₀).U, (a.run.data k).final.Aligned)
    {c : ℝ} (hcost : ∀ᶠ k in (W₀).U, (W₀).t k * a.run.cost k ≤ c)
    (j : Test) :
    WireDecay.Within ((Calculation.ofAligned a ha).leftGate j) (5 / 3 * c) := by
  have cost := a.run.rel_cost_le hcost
  have arc : WireDecay.Within (Cloud.relArcGate a.cost) (5 / 3 * c) := by
    apply OrderedBounds.install_within
    exact cost
  rw [Calculation.leftGate]
  split
  · rw [← zero_add (5 / 3 * c)]
    apply WireDecay.Within.product
    · apply TerminalFrames.Sweep.gateOf_within
    · exact arc.mul_perm _
  · have common : WireDecay.Within (Cloud.relCommonGate a.cost) (5 / 3 * c) := by
      apply OrderedBounds.install_within
      exact cost
    exact common

/-- Apply at a row of `LeafRows` using the costs chosen before the
test. A reset, last step or transfer given by a permutation contributes
zero, by `WireDecay.perm`. The consumed order is exactly the one in
`LeafRows.shared_cover` and `LeafRows.frozen_cover`. -/
theorem forward_allowance
    (ha : ∀ᶠ k in (W₀).U, (a.run.data k).final.Aligned) (j : Test)
    (reset last transfer : ValuedAction.Gate W₀ (active a.run))
    {ρ X₀ R L T K₀ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ᶠ k in (W₀).U, (W₀).t k * a.run.cost k ≤ ρ * X₀)
    (hr : WireDecay.Within reset (ρ * R))
    (hl : WireDecay.Within last (ρ * L))
    (ht : WireDecay.Within transfer (ρ * T))
    (hK : 5 / 3 * X₀ + R + (T + L) ≤ K₀) :
    ∃ x y z : ℝ,
      WireDecay.Within (WindowReindex.product ((Calculation.ofAligned a ha).leftGate j) reset) x ∧
      WireDecay.Within last y ∧ WireDecay.Within transfer z ∧ x + (z + y) ≤ ρ * K₀ := by
  refine ⟨_, _, _, (a.leftGate_within ha hc j).product hr, hl, ht, ?_⟩
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hK hρ)

end Row
end MarkedWindows
end
end SectionConjecture.LogBound
