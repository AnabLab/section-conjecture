import SectionConjecture.LogBound.CorrectionSlots.PlaybackRates
import SectionConjecture.LogBound.Coding.ArcFunding
import OAI.NumberTheory.Transcendence.Arith.Exponent.Basic

/-!
# Charge the physical slots against the actual ramp

Point coordinates cost the ordinary exponent only for terms independent
of the shutter. In the two changes those coordinates are absent. The
factorial can grow, but its multiplicity is at most R per ramp unit.
These two exceptions leave every charge within a constant times the
ramp length, strictly below the depth at every admitted pair.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

open Filter Real Scales PriceBounds Coding Coding.OutputJets PhysicalRatios
open OAI.NumberTheory.Transcendence Groups Arith
open scoped Classical

/-- Logarithmic bounds on point, basis, time, binary, ramp, denominator,
shutter and factorial slots in their physical order. -/
def slotBudget (V : FI) (B : Band) (k C : ℝ) (fixed : Bool) : output V → ℝ :=
  Sum.elim (Sum.elim (fun _ => if fixed then C * k ^ (B.α + 10 * B.upper) else 0) (fun _ => C))
    ![C, C, 0, 0, C, k ^ (5 * B.upper)]

/-- Every logarithmic allowance is nonnegative on the retained range. -/
theorem slotBudget_nonneg (V : FI) (B : Band) {k C : ℝ} (hk : 1 ≤ k) (hC : 1 ≤ C)
    (fixed : Bool) : 0 ≤ slotBudget V B k C fixed := by
  have hk' := zero_le_one.trans hk
  have hc := zero_le_one.trans hC
  rintro ((i | u) | i)
  · change 0 ≤ if fixed then C * k ^ (B.α + 10 * B.upper) else 0
    split <;> positivity
  · exact hc
  · fin_cases i
    · exact hc
    · exact hc
    · exact le_rfl
    · exact le_rfl
    · exact hc
    · exact Real.rpow_nonneg hk' _

variable {V : FI} {B : Band} {k C G c : ℝ} {R D₁ D₂ : ℕ}

private theorem ratios_le {p b d h f M : ℝ}
    (hp : p ≤ M) (hb : b ≤ M) (hm : 1 ≤ M) (hd : d ≤ M) (hh : h ≤ M) (hf : f ≤ M) :
    ∀ j : output V, ratios V p b d h f j ≤ M := by
  rintro (j | j)
  · exact hp
  · fin_cases j
    · exact hp
    · exact hb
    · exact hm
    · exact hd
    · exact hh
    · exact hf

private theorem below_ramp (B : Band) (hk : 1 ≤ k) :
    k ^ (B.α + 10 * B.upper + B.τ₁) ≤ ramp B k ∧
    k ^ B.τ₁ ≤ ramp B k ∧ ordinary B k ≤ ramp B k ∧ k ^ (5 * B.upper) ≤ ramp B k := by
  unfold ramp ordinary
  refine ⟨rpow_le_rpow_of_exponent_le hk ?_, rpow_le_rpow_of_exponent_le hk ?_,
    rpow_le_rpow_of_exponent_le hk ?_, rpow_le_rpow_of_exponent_le hk ?_⟩ <;>
    simp only [Band.α, Band.τ₁, Band.lower, Band.upper] <;> linarith [B.gamma.1, B.gamma.2]

private theorem point_charge (hk : 1 ≤ k) (hC : 1 ≤ C) (hG : 1 ≤ G)
    (f : output V → ℝ) (fixed : Bool)
    (rates : ∀ j, f j ≤ G * ramp B k) (fact : f (.inr 5) ≤ G)
    (point : fixed = true → ∀ i, f (.inl (.inl i)) ≤ k ^ B.τ₁) :
    ∀ j, f j * slotBudget V B k C fixed j ≤ G * ramp B k * C := by
  have hk' := zero_lt_one.trans_le hk
  have pos := zero_lt_one.trans_le (code.ramp_one B hk)
  have posC := zero_lt_one.trans_le hC
  have posG := zero_lt_one.trans_le hG
  have nonneg := zero_le_one.trans hG
  have pay : G * ramp B k ≤ G * ramp B k * C :=
    le_mul_of_one_le_right (by positivity) hC
  have zero : 0 ≤ G * ramp B k * C := by positivity
  have ord (j) := mul_le_mul_of_nonneg_right (rates j) (zero_le_one.trans hC)
  rintro ((i | u) | j)
  · change f (.inl (.inl i)) * (if fixed then C * k ^ (B.α + 10 * B.upper) else 0) ≤ _
    split
    · rename_i h
      refine (mul_le_mul_of_nonneg_right (point h i) (by positivity)).trans ?_
      rw [mul_left_comm, ← rpow_add hk', add_comm B.τ₁, mul_comm C]
      exact mul_le_mul_of_nonneg_right
        ((below_ramp B hk).1.trans (le_mul_of_one_le_left pos.le hG)) posC.le
    · rw [mul_zero]
      exact zero
  · exact ord _
  · fin_cases j
    · exact ord _
    · exact ord _
    · exact (mul_zero _).le.trans zero
    · exact (mul_zero _).le.trans zero
    · exact ord _
    · exact (mul_le_mul fact (below_ramp B hk).2.2.2 (by positivity) nonneg).trans pay

private theorem sum_charge (hk : 1 ≤ k) (hC : 1 ≤ C) (hG : 1 ≤ G)
    (f : output V → ℝ) (fixed : Bool)
    (rates : ∀ j, f j ≤ G * ramp B k) (fact : f (.inr 5) ≤ G)
    (point : fixed = true → ∀ i, f (.inl (.inl i)) ≤ k ^ B.τ₁) :
    rampCharge (.inr 2) f (slotBudget V B k C fixed) ≤
      (Fintype.card (output V) * G * C) * ramp B k := by
  have pos := zero_lt_one.trans_le (code.ramp_one B hk)
  have posC := zero_lt_one.trans_le hC
  have posG := zero_lt_one.trans_le hG
  unfold rampCharge
  refine (Finset.sum_le_card_nsmul _ _ _
    (fun j _ => point_charge hk hC hG f fixed rates fact point j)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
    (by positivity : 0 ≤ G * ramp B k * C)).trans_eq ?_
  ring

/-- One rate cap and two charges for both changes. The constant is
chosen from the fixed transmission data, before the admissible pair. -/
theorem eventually_ramp_envelope (V : FI) (B : Band) (R D₁ D₂ : ℕ)
    (c : ℝ) (hC : 1 ≤ C) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ᶠ k : ℝ in atTop, ∀ {a s : ℝ}, B.admits a s →
      rampCharge (.inr 2) (common V B k R) (slotBudget V B k C true) ≤ k ^ s / 2 ∧
      ∀ step : Bool,
        let f := combined (common V B k R) (extra V B k c R D₁) (extra V B k c R D₂) step
        (∀ j, f j ≤ G * ramp B k) ∧
          rampCharge (.inr 2) f (slotBudget V B k C false) ≤ k ^ s / 2 := by
  let G := max (max (max c (code.binaryFactor R c)) ((R : ℝ) + 1)) (max (D₁ : ℝ) D₂)
  have hg : (R : ℝ) + 1 ≤ G := (le_max_right _ _).trans (le_max_left _ _)
  have hG : 1 ≤ G := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hg
  have hR : (R : ℝ) ≤ G := (le_add_of_nonneg_right zero_le_one).trans hg
  have small : 1 - B.lower / 2 < 1 - B.δ := by
    unfold Band.lower Band.upper Band.δ
    linarith [B.small, B.positive]
  refine ⟨G, hG, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_mul_rpow_lt small (2 * (Fintype.card (output V) * G * C))]
    with k hk cost
  intro a s adm
  have pos := zero_lt_one.trans_le (code.ramp_one B hk)
  have bound : Fintype.card (output V) * G * C * ramp B k ≤ k ^ s / 2 := by
    have upper := cost.le.trans (rpow_le_rpow_of_exponent_le hk adm.2.1)
    unfold ramp
    linarith only [upper]
  have cap : G ≤ G * ramp B k :=
    le_mul_of_one_le_right (zero_le_one.trans hG) (code.ramp_one B hk)
  have pay : ramp B k ≤ G * ramp B k := le_mul_of_one_le_left pos.le hG
  have ordinary : ∀ j, common V B k R j ≤ G * ramp B k :=
    ratios_le ((below_ramp B hk).2.1.trans pay) ((below_ramp B hk).2.2.1.trans pay)
      (hG.trans cap) (zero_le_one.trans (hG.trans cap)) (zero_le_one.trans (hG.trans cap))
      (hR.trans cap)
  have change (d : ℕ) (hd : (d : ℝ) ≤ G) : ∀ j, extra V B k c R d j ≤ G * ramp B k := by
    apply ratios_le _ _ (hG.trans cap) (hg.trans cap) (hd.trans cap) (hR.trans cap)
    · exact mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) pos.le
    · exact mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) pos.le
  have one := change D₁ ((le_max_left _ _).trans (le_max_right _ _))
  have two := change D₂ ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨(sum_charge hk hC hG _ true ordinary hR (fun _ _ => le_rfl)).trans bound, ?_⟩
  intro step f
  have rates (j) : f j ≤ G * ramp B k := by
    dsimp only [f, combined]
    split
    · exact max_le (max_le (ordinary j) (one j)) (two j)
    · exact max_le (max_le (ordinary j) (one j)) (ordinary j)
  have fact : f (.inr 5) ≤ G := by
    dsimp only [f, combined]
    split <;> exact max_le (max_le hR hR) hR
  exact ⟨rates, (sum_charge hk hC hG f false rates fact (by simp)).trans bound⟩

end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
