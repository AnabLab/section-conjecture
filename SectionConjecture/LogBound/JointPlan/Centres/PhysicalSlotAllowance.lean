import SectionConjecture.LogBound.JointPlan.Centres.OutputSlotBounds
import SectionConjecture.LogBound.Coding.RampPrice
import SectionConjecture.LogBound.MovingGates.ArcDenominators
import SectionConjecture.LogBound.PriceBounds.Rates

/-!
# Common output slots at the physical cutoff

The denominator and factorial are the ones used by the two changes.
The time and basis entries come from a fixed number field. The only
varying entry outside the point list and the two integers is the ramp.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Filter Real Scales Coding PriceBounds MovingGates.Radial

namespace FactorialColumns

variable {V : FI} {D J : ℕ}

/-- Common location of the enlarged list. The shutter starts at 2. -/
def commonValues (x : V.α → ℂˣ) (β θ u : ℂˣ) (hD : 0 < D) (hJ : 0 < J) :
    OutputJets.output V → ℂˣ
  | .inl (.inl i) => x i
  | .inl (.inr _) => β
  | .inr i =>
      let two : ℂˣ := Units.mk0 2 (by norm_num)
      ![θ, two, u, (Units.mk0 (D : ℂ) (Nat.cast_ne_zero.mpr hD.ne'))⁻¹, two,
        Units.mk0 (J : ℂ) (Nat.cast_ne_zero.mpr hJ.ne')] i

theorem commonValues_base (x : V.α → ℂˣ) (β θ u : ℂˣ) (hD : 0 < D) (hJ : 0 < J) :
    OutputJets.Base D J (fun i => (commonValues x β θ u hD hJ i).val) := by
  refine ⟨rfl, (commonValues x β θ u hD hJ (.inr 2)).ne_zero, ?_, rfl, hJ⟩
  exact (Units.mk0 (D : ℂ) (Nat.cast_ne_zero.mpr hD.ne')).val_inv

end FactorialColumns

variable (B : Band) (p : Nat.Primes) (m R : ℕ)

/-- The cutoff for the denominator is strictly below every retained s.
The same bound pays for the factorial of the actual finite code. -/
theorem eventually_code_slots (hR : 0 < R) :
    ∀ᶠ k : ℝ in atTop, ∀ e s, B.admits e s →
      ((multiplier p ⌊ramp B k⌋₊ ^ m : ℕ) : ℝ) ≤ exp (k ^ s) ∧
      ((code B true R R k).H : ℝ) ≤ exp (k ^ s) := by
  have gap : 0 < B.lower / 2 - B.δ := by
    unfold Band.lower Band.upper Band.δ
    linarith [B.small, B.positive]
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop gap).eventually_ge_atTop (7 * (m : ℝ)),
      code.factorial_price B true R R] with k hk hm hJ
  intro e s hadm
  have hk₀ := zero_lt_one.trans_le hk
  have hr : 0 ≤ ramp B k := Real.rpow_nonneg hk₀.le _
  constructor
  · have hd : 0 < multiplier p ⌊ramp B k⌋₊ ^ m := pow_pos (multiplier_pos ..) _
    have hd' : (0 : ℝ) < ((multiplier p ⌊ramp B k⌋₊ ^ m : ℕ) : ℝ) := by exact_mod_cast hd
    rw [← Real.log_le_iff_le_exp hd']
    refine (log_multiplier p _ m).trans ?_
    calc
      _ ≤ 7 * (m : ℝ) * ramp B k := by
        linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le hr) (Nat.cast_nonneg (α := ℝ) m)]
      _ ≤ k ^ (B.lower / 2 - B.δ) * ramp B k := mul_le_mul_of_nonneg_right hm hr
      _ = k ^ (1 - B.δ) := by
        rw [ramp, ← Real.rpow_add hk₀]
        congr 1
        ring
      _ ≤ k ^ s := Real.rpow_le_rpow_of_exponent_le hk hadm.2.1
  · let J := (code B true R R k).H
    have hfac : 1 ≤ (R.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos R
    have hs : 5 * B.upper ≤ s := by linarith [code.upper_pos B, (B.admitted_common hadm).digits]
    calc
      (J : ℝ) ≤ 1 + (J : ℝ) := le_add_of_nonneg_left zero_le_one
      _ ≤ (1 + (J : ℝ)) ^ R :=
        le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hR.ne'
      _ ≤ (R.factorial : ℝ) * (1 + (J : ℝ)) ^ R :=
        le_mul_of_one_le_left (by positivity) hfac
      _ ≤ exp (k ^ (5 * B.upper)) := hJ
      _ ≤ exp (k ^ s) := Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hk hs)

/-- Uniform over the finite set of embeddings of the fixed ground field. -/
private theorem eventually_fixed_slots {F : Type} [Field F] [NumberField F]
    (β θ : F) (a : ℕ) :
    ∀ᶠ k : ℝ in atTop, ∀ e s, B.admits e s →
      let K := exp (k ^ s)
      (a : ℝ) ≤ K ∧ unitBound K tatePeriodUnit ∧
      ∀ σ : F →ₐ[ℚ] ℂ, ∀ y : ℂˣ, y.val = σ β ∨ y.val = σ θ ∨ y.val = 2 → unitBound K y := by
  let cost (w : ℂ) := max ‖w‖ ‖w⁻¹‖
  obtain ⟨T, hT⟩ := Finite.exists_le (fun σ : F →ₐ[ℚ] ℂ => max (cost (σ β)) (cost (σ θ)))
  let M := max (max (a : ℝ) (cost tatePeriod)) (max T (cost 2))
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop
    (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop M] with k hk hm
  intro e s hadm K
  have hs : 1 / 2 ≤ s := by linarith [(B.admitted_common hadm).floor]
  have hMK : M ≤ K := hm.trans ((Real.rpow_le_rpow_of_exponent_le hk hs).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  obtain ⟨hp, hq⟩ := max_le_iff.mp hMK
  obtain ⟨ha, ht⟩ := max_le_iff.mp hp
  obtain ⟨ht', htwo⟩ := max_le_iff.mp hq
  have of_cost (y : ℂˣ) (h : cost y.val ≤ K) : unitBound K y := by
    unfold unitBound
    rw [Units.val_inv_eq_inv_val]
    exact max_le_iff.mp h
  refine ⟨ha, of_cost tatePeriodUnit ht, fun σ y hy => of_cost y ?_⟩
  obtain ⟨hb, hθ⟩ := max_le_iff.mp ((hT σ).trans ht')
  rcases hy with he | he | he
  · exact he.symm ▸ hb
  · exact he.symm ▸ hθ
  · exact he.symm ▸ htwo

set_option maxHeartbeats 400000 in
/-- All common conversion inputs for any lift with the prescribed slots.
The chosen arithmetic constant for the ordinary coordinates is one. -/
theorem eventually_physical_slots {F : Type} [Field F] [NumberField F]
    (β θ : F) (a : ℕ) (hR : 0 < R) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s →
      let K := exp ((k : ℝ) ^ s)
      (a : ℝ) ≤ K ∧ unitBound K tatePeriodUnit ∧
      ∀ {V : FI} {L ι : Type} [Field L] {x : V.α → L} {f : ι → MvPolynomial V.α L}
        {σ : L →+* ℂ} (τ : F →ₐ[ℚ] ℂ) (y : OutputJets.output V → ℂˣ),
        OutputJets.Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H
          (fun i => (y i).val) →
        OrdinaryAt B k R x f σ →
        (∀ i, (y (.inl (.inl i))).val = σ (x i)) →
        (y (.inl (.inr ()))).val = τ β → (y (.inr 0)).val = τ θ →
        ‖(y (.inr 2)).val‖ = exp (-((k : ℝ) ^ s)) → (y (.inr 4)).val = 2 →
        (∀ i, unitBound K (y i)) ∧ 1 ≤ ‖(y (.inr 5)).val‖ := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hn.eventually (eventually_code_slots B p m R hR),
      hn.eventually (eventually_fixed_slots B β θ a)] with k hk hc hf
  intro e s hadm K
  obtain ⟨hD, hJ⟩ := hc e s hadm
  obtain ⟨ha, ht, hfix⟩ := hf e s hadm
  refine ⟨ha, ht, ?_⟩
  intro V L ι inst x f σ τ y base ordinary points basis time hu shutter
  refine factorial_output_slots y base ordinary hk hadm le_rfl points hD hJ
    (hfix τ _ (.inl basis)) (hfix τ _ (.inr (.inl time))) ?_ (hfix τ _ (.inr (.inr shutter)))
  change unitBound K (y (.inr 2))
  unfold unitBound
  rw [Units.val_inv_eq_inv_val, norm_inv, hu, ← Real.exp_neg, neg_neg]
  exact ⟨Real.exp_le_exp.mpr (neg_le_self (Real.rpow_nonneg (Nat.cast_nonneg _) _)), le_rfl⟩

end SectionConjecture.LogBound.JointPlan.Centres
