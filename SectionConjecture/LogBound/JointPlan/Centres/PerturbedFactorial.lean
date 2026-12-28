import SectionConjecture.LogBound.JointPlan.Centres.ChosenFactorial
import SectionConjecture.LogBound.JointPlan.Centres.PoweredPoint

/-!
# Factorial allowance at the actual common endpoint

The marked centre before the displacement is read by the ordinary chart.
Only the constant terms of the marked powers are matched to that chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters Arith
open Filter Scales Coding PriceBounds MovingGates.Radial

variable (B : Band) (q : Nat.Primes) (m : ℕ)

private theorem double_unitBound {K₀ : ℝ} {x : ℂˣ} (hx : unitBound K₀ x) :
    unitBound (2 * K₀) x := by
  have hk : K₀ ≤ 2 * K₀ := by linarith [(norm_nonneg _).trans hx.1]
  exact ⟨hx.1.trans hk, hx.2.trans hk⟩

private theorem double_exp_le {e s : ℝ} (hadm : B.admits e s) {k : ℕ} (hk : 2 ≤ k) :
    2 * Real.exp ((k : ℝ) ^ s) ≤ Real.exp (2 * (k : ℝ) ^ s) := by
  have hs : 0 ≤ s := by linarith [(B.admitted_common hadm).floor]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h : 2 ≤ Real.exp ((k : ℝ) ^ s) := by
    linarith [Real.one_le_rpow hk' hs, Real.add_one_le_exp ((k : ℝ) ^ s)]
  rw [two_mul ((k : ℝ) ^ s), Real.exp_add]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

section

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {N : ℕ} [NeZero N]
    {σ : K →+* completedAt none} {w : L → completedAt none} {e : L → ℕ+} {g : L → ℝ}
    {V : FI}

/-- For the auxiliary estimate, retain the physical time, basis and other
stationary slots verbatim. Use only the undisplaced point powers. -/
private def undisplaced (X : PointRoots.Sample V.α N σ w e g)
    (y : OutputJets.output V → ℂˣ) : OutputJets.output V → ℂˣ :=
  Sum.elim (Sum.elim
    (fun i => Units.mk0 (σ (X.P i ^ N)) ((map_ne_zero σ).mpr (pow_ne_zero _ (X.nonzero i))))
    (fun b => y (.inl (.inr b)))) (fun j => y (.inr j))

private theorem displaced_slots {D : ℕ} {G : EncodingParameters} {β θ : K}
    (U : ShutterRoots.Marking N D G β θ) (hβ : β ≠ 0)
    (X : PointRoots.Sample V.α N σ w e g) (u t : ℂˣ) {K₀ : ℝ} :
    let y := U.values (V := V) hβ σ (X.roots (RingHom.id ℂ)) u t
    (∀ i, unitBound K₀ (undisplaced X y i)) → ∀ i, unitBound (2 * K₀) (y i) := by
  intro y h i
  rcases i with (i | b) | j
  · exact powered_unitBound X i (h (.inl (.inl i))) rfl
  · exact double_unitBound (h (.inl (.inr b)))
  · exact double_unitBound (h (.inr j))

end

set_option maxHeartbeats 400000 in
/-- Use `PointRoots.Sample` as in the initial motions. The extra factor
two in both unit estimates is absorbed by the same factorial allowance. -/
theorem eventually_perturbed_factorial (R : ℕ) {F : Type} [Field F] [NumberField F]
    (β θ : F) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s →
      ∀ {S : MarkedWires.Shape} {h d : ℕ} {H : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S H) (ι : a.jets.equationGenerators.α ↪ T.α),
      let A := onColumns T W a ι
      ∀ (p : Location A false) {K : Type} [Field K] [CharZero K] (φ : F →+* K)
        (σ : K →+* completedAt none) {N : ℕ} [NeZero N]
        (U : ShutterRoots.Marking N (multiplier q ⌊ramp B k⌋₊ ^ m)
          (code B true R R k) (φ β) (φ θ)) (hβ : φ β ≠ 0)
        {L : Type} [Fintype L] {w : L → completedAt none} {n : L → ℕ+} {g : L → ℝ}
        (X : PointRoots.Sample A.jets.pointVariables.α N σ w n g) (u t : ℂˣ) (z : Fin h → ℂ),
        (∀ i, σ (X.P i ^ N) = p.point i) → p.theta = σ (φ θ) → σ U.time = t.val →
        p.inputScale = A.scales c →
        OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding →
        ‖((u ^ N : ℂˣ) : ℂ)‖ = Real.exp (-((k : ℝ) ^ s)) → (∀ j, ‖z j‖ ≤ (k : ℝ)) →
        let y := U.values (V := A.jets.pointVariables) hβ σ (X.roots (RingHom.id ℂ)) u t
        let E := torusAt p tatePeriodUnit y (A.chosenOutputLog y z) (.inr 2) (.inr 5)
        (∀ i, ‖E.output i‖ ≤ (k : ℝ) ^ 2) ∧
        ∃ D : ℝ, Conversion E D ∧
          D ≤ Real.exp (factorialAllowance (Nat.card a.jets.pointVariables.α) R * (k : ℝ) ^ s) := by
  by_cases hR : 0 < R
  case neg =>
    refine Eventually.of_forall ?_
    intro k e s hadm S h d H T W a
    exact (hR a.order_pos).elim
  have hn : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hn.eventually (eventually_ge_atTop (2 + Real.pi)),
    eventually_physical_slots B q m R β θ c hR] with k hk hC slots
  intro e s hadm S h d H T W a ι A p K _ _ φ σ N _ U hβ L _ w n g X u t z
    hP hθ ht hp ho hu hz y E
  let V := A.jets.pointVariables
  let Y := X.roots (RingHom.id ℂ)
  let y₀ := undisplaced (V := V) X y
  have base := U.base (V := V) hβ σ Y u t
  have base₀ : OutputJets.Base (V := V) (multiplier q ⌊ramp B k⌋₊ ^ m)
      (code B true R R k).H (fun i => (y₀ i).val) :=
    ⟨base.binary, base.ramp, base.denominator, base.factorial, base.positive⟩
  obtain ⟨hcK, hτ, check⟩ := slots e s hadm
  have time := U.values_time_common (V := V) hβ σ Y u t ht
  obtain ⟨hy₀, hj⟩ := check (V := V) (σ.comp φ).toRatAlgHom y₀ base₀ ho hP
    (U.basis (V := V) hβ σ Y u t) time hu (U.shutter (V := V) hβ σ Y u t)
  have hy := displaced_slots (V := V) U hβ X u t hy₀
  have htime : ‖p.theta‖ ≤ 2 * Real.exp ((k : ℝ) ^ s) ∧
      ‖p.theta⁻¹‖ ≤ 2 * Real.exp ((k : ℝ) ^ s) := by
    have hh := hy (.inr 0)
    rw [unitBound, Units.val_inv_eq_inv_val] at hh
    rw [hθ, ← time]
    exact hh
  have hc' : (c : ℝ) ≤ 2 * Real.exp ((k : ℝ) ^ s) := by
    linarith [Real.exp_pos ((k : ℝ) ^ s)]
  obtain ⟨hL, D, conv, price⟩ := chosen_torusAt_allowance (C := 2) p y z (.inr 2) (.inr 5)
    hc hp hc' (double_unitBound hτ) hy hj htime hk hadm hC hz (double_exp_le B hadm hk)
  refine ⟨hL, D, conv, ?_⟩
  change D ≤ Real.exp (allowanceConstant (OutputJets.output a.jets.pointVariables)
    R (max 2 4) * (k : ℝ) ^ s) at price
  rw [show max (2 : ℝ) 4 = max 1 4 by norm_num, allowanceConstant_output] at price
  exact price

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
