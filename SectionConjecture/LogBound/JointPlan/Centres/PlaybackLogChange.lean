import SectionConjecture.LogBound.JointPlan.Centres.ChosenFactorial
import SectionConjecture.LogBound.JointPlan.Centres.NearbyOutputLog
import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags
import OAI.NumberTheory.Transcendence.Arith.Exponent.Basic

/-!
# Logarithmic changes on a displaced physical tuple

A bounded change of the marked logarithm controls both the new coordinate
and its reciprocal. The bound on the original tuple therefore pays for the
inverse logarithmic substitution and the entire ramp jet on either shutter.
Only the point count and the order enter the eventual cutoff for a fixed band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Arith Groups PadicSchanuel.Polylogarithm
open Filter Scales Coding Coding.OutputJets Equations.Jet

/-- The logarithm and the two jet bounds used in the physical Taylor comparison. -/
structure PhysicalJetBounds (R k : ℕ) {V : FI} (y : output V → ℂˣ) (Y : output V → ℂ) : Prop where
  spin_eq : spin ∘ Y = fun i => (y i).val
  two : 2 ≤ (k : ℝ) ^ 2 + 1
  log_norm : ‖Y‖ ≤ (k : ℝ) ^ 2 + 1
  ramp : ∀ j : Fin R, JetBound (Real.exp k) (rampAt y (.inr 2) (.inr 5) R (j.val + 1)).val
  change : ∀ (j : Fin R) (x : Ambient.Space ℂ (output V) (j.val + 1)), JetBound 1 x →
    JetBound (Real.exp k) ((logChange j.val tatePeriodUnit (fun i => some (y i))).symm x)

private theorem spin_near_bound {x : ℝ} (ht : ‖tatePeriod‖ ≤ x) {Y Z : ℂ}
    (near : ‖Y - Z‖ ≤ 1) (hz : ‖spin Z‖ ≤ Real.exp x) :
    ‖spin Y‖ ≤ Real.exp (max 1 4 * x) := by
  have h : ‖spin (Y - Z)‖ ≤ Real.exp x := by
    rw [spin, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) near).trans ht
  have eq : spin Y = spin (Y - Z) * spin Z := by rw [← spin_add, sub_add_cancel]
  rw [eq, norm_mul]
  refine (mul_le_mul h hz (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, ← two_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) ((norm_nonneg _).trans ht)

private theorem displaced_unit {x : ℝ} (ht : ‖tatePeriod‖ ≤ x) {z y : ℂˣ} {Z Y : ℂ}
    (hz : spin Z = z.val) (hy : spin Y = y.val) (hu : unitBound (Real.exp x) z)
    (near : ‖Y - Z‖ ≤ 1) : unitBound (Real.exp (max 1 4 * x)) y := by
  constructor
  · rw [← hy]
    exact spin_near_bound ht near (by rw [hz]; exact hu.1)
  · rw [Units.val_inv_eq_inv_val, ← hy, ← spin_neg]
    apply spin_near_bound ht (Z := -Z)
    · rw [neg_sub_neg, norm_sub_rev]
      exact near
    · rw [spin_neg, hz, ← Units.val_inv_eq_inv_val]
      exact hu.2

private theorem playback_jet_bounds {V : FI} {D J R k : ℕ} {x : ℝ}
    (hk : 1 ≤ (k : ℝ)) (hx : 1 ≤ x)
    (ht : ‖tatePeriod‖ ≤ x) (hi : ‖(tatePeriodUnit⁻¹).val‖ ≤ x)
    (cost : factorialAllowance (Nat.card V.α) R * x ≤ k)
    (z y : output V → ℂˣ) (Z : output V → ℂ)
    (units : ∀ i, unitBound (Real.exp x) (z i))
    (logs : ∀ i, ‖Z i‖ ≤ (k : ℝ) ^ 2)
    (mark : ∀ i, Complex.exp (tatePeriod * Z i) = (z i).val)
    (near : ∀ i, ‖nearbyOutputLog z y Z i - Z i‖ ≤ 1)
    (base : Base D J (fun i => (y i).val)) :
    PhysicalJetBounds R k y (nearbyOutputLog z y Z) := by
  let K := Real.exp (max 1 4 * x)
  have hxK : x ≤ K := by
    refine (le_mul_of_one_le_left (zero_le_one.trans hx) (le_max_left 1 4)).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hK := hx.trans hxK
  have hτ : unitBound K tatePeriodUnit := ⟨ht.trans hxK, hi.trans hxK⟩
  have hy (i) : spin (nearbyOutputLog z y Z i) = (y i).val :=
    nearbyOutputLog_exp z y Z i (mark i)
  have bound (i) : unitBound K (y i) :=
    displaced_unit ht (Z := Z i) (mark i) (hy i) (units i) (near i)
  have hJ : 1 ≤ ‖(y (.inr 5)).val‖ := by
    have eq : (y (.inr 5)).val = J := base.factorial
    rw [eq, Complex.norm_natCast]
    exact_mod_cast base.positive
  have price : slotConstant (output V) R * K ^ (R * R + 1) ≤ Real.exp k := by
    refine (allowance_bound (output V) R (C := max 1 4) hx
      (zero_le_one.trans hK) le_rfl).trans ?_
    rw [allowanceConstant_output]
    exact Real.exp_le_exp.mpr cost
  refine ⟨funext hy, ?_, ?_, fun j => ?_, fun j u hu => ?_⟩
  · linarith [one_le_pow₀ hk (n := 2)]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [add_comm]
    exact (norm_le_norm_sub_add _ (Z i)).trans (add_le_add (near i) (logs i))
  · exact (rampAt_bound y (.inr 2) (.inr 5) hK bound hJ j).1.mono price
  · have hz : ∀ i w, some (y i) = some w → unitBound K w := by
      intro i w he
      rw [← Option.some.inj he]
      exact bound i
    apply (logChange_bounds (z := fun i => some (y i)) hτ hz hu).2.mono
    refine (logChangePrice_uniform _ R hK j).trans (le_trans ?_ price)
    exact mul_le_mul (le_max_of_le_right (le_max_left _ _))
      (pow_le_pow_right₀ hK (Nat.le_succ _)) (pow_nonneg (zero_le_one.trans hK) _)
      (zero_le_one.trans (le_max_left _ _))

/-- The same cutoff works for all physical tuples of this arity, both shutter
settings and every permissible choice of logarithm on the original point. -/
theorem eventually_physical_jets (B : Band) (n R : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {a s : ℝ}, B.admits a s → ∀ {V : FI}, Nat.card V.α = n →
      ∀ (z y : output V → ℂˣ) (Z : output V → ℂ),
      (∀ i, unitBound (Real.exp ((k : ℝ) ^ s)) (z i)) →
      (∀ i, ‖Z i‖ ≤ (k : ℝ) ^ 2) →
      (∀ i, Complex.exp (tatePeriod * Z i) = (z i).val) →
      (∀ i, ‖nearbyOutputLog z y Z i - Z i‖ ≤ 1) →
      ∀ {D J : ℕ}, Base D J (fun i => (y i).val) →
      PhysicalJetBounds R k y (nearbyOutputLog z y Z) := by
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have gap : 1 - B.δ / 2 < 1 := by unfold Band.δ; linarith [B.positive]
  let M := max ‖tatePeriod‖ ‖(tatePeriodUnit⁻¹).val‖
  have large := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop M
  filter_upwards [hn.eventually (eventually_ge_atTop 1), hn.eventually large,
    hn.eventually (eventually_mul_rpow_lt gap (factorialAllowance n R))] with k hk hm hc
  intro a s hadm V card z y Z units logs mark near D J base
  have floor : 1 / 2 ≤ s := by linarith [(B.admitted_common hadm).floor]
  have per := max_le_iff.mp (hm.trans (Real.rpow_le_rpow_of_exponent_le hk floor))
  refine playback_jet_bounds (x := (k : ℝ) ^ s) hk (Real.one_le_rpow hk (by linarith))
    per.1 per.2 ?_ z y Z units logs mark near base
  rw [card]
  rw [Real.rpow_one] at hc
  have pos : 0 ≤ factorialAllowance n R := by
    unfold factorialAllowance allowanceConstant
    exact add_nonneg (zero_le_one.trans (le_max_left ..)) (by positivity)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk hadm.2.2) pos).trans hc.le

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
