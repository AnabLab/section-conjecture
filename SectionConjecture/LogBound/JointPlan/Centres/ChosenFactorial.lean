import SectionConjecture.LogBound.JointPlan.Centres.PhysicalSlotAllowance

/-!
# The common logarithmic extension on the factorial columns

The ordinary point and time slots are the entries of the common location.
The multiplier uses the ramp and the factorial of the physical code.
The final constant only depends on the point count and the jet order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Filter Scales Coding PriceBounds MovingGates.Radial

private theorem card_low_le {σ τ : Type} [Finite σ] [Finite τ] (e : σ ≃ τ) (n : ℕ) :
    Fintype.card (Low σ n) ≤ Fintype.card (Low τ n) := by
  let f : Low σ n → Low τ n := fun u => ⟨u.val.mapDomain e, by
    rw [Finsupp.degree_mapDomain]
    exact u.prop⟩
  refine Fintype.card_le_of_injective f ?_
  intro u v h
  apply Subtype.ext
  apply Finsupp.mapDomain_injective e.injective
  exact congrArg Subtype.val h

theorem allowanceConstant_equiv {σ τ : Type} [Finite σ] [Finite τ] (e : σ ≃ τ)
    (R : ℕ) (C : ℝ) :
    allowanceConstant σ R C = allowanceConstant τ R C := by
  have h : logChangeConstant σ R = logChangeConstant τ R := by
    unfold logChangeConstant
    refine Finset.sum_congr rfl ?_
    intro i _
    have he := le_antisymm (card_low_le e (i.val + 1)) (card_low_le e.symm (i.val + 1))
    unfold logChangePrice
    rw [he]
  simp only [allowanceConstant, slotConstant, h]

/-- The point count can be the single integer used by exists_retained_reference. -/
def factorialAllowance (n R : ℕ) : ℝ :=
  allowanceConstant ((Fin n ⊕ Unit) ⊕ Fin 6) R 4

theorem allowanceConstant_output (V : FI) (R : ℕ) :
    allowanceConstant (OutputJets.output V) R (max 1 4) =
      factorialAllowance (Nat.card V.α) R := by
  let e : OutputJets.output V ≃ ((Fin (Nat.card V.α) ⊕ Unit) ⊕ Fin 6) :=
    Equiv.sumCongr (Equiv.sumCongr (Finite.equivFin V.α) (Equiv.refl Unit)) (Equiv.refl (Fin 6))
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 4)]
  exact allowanceConstant_equiv e R 4

variable (B : Band) (q : Nat.Primes) (m : ℕ)

section Values

variable (k : ℕ) {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} (p : Location A false) (hx : ∀ i, p.point i ≠ 0) (b u : ℂˣ)

/-- A nonzero ordinary point, the actual embedded basis element, and
the common location's own time. No second time parameter is needed. -/
def chosenValues : OutputJets.output A.jets.pointVariables → ℂˣ :=
  commonValues (V := A.jets.pointVariables)
    (D := multiplier q ⌊ramp B k⌋₊ ^ m) (J := (code B true R R k).H)
    (fun i => Units.mk0 (p.point i) (hx i)) b (Units.mk0 p.theta p.theta_ne) u
    (pow_pos (multiplier_pos ..) _) (pow_pos (Nat.factorial_pos _) _)

theorem chosenValues_base :
    OutputJets.Base (multiplier q ⌊ramp B k⌋₊ ^ m) (code B true R R k).H
      (fun i => (chosenValues B q m k p hx b u i).val) :=
  commonValues_base (V := A.jets.pointVariables)
    (D := multiplier q ⌊ramp B k⌋₊ ^ m) (J := (code B true R R k).H)
    (fun i => Units.mk0 (p.point i) (hx i)) b (Units.mk0 p.theta p.theta_ne) u
    (pow_pos (multiplier_pos ..) _) (pow_pos (Nat.factorial_pos _) _)

theorem chosenValues_time :
    (chosenValues B q m k p hx b u (.inr 0)).val = p.theta := rfl

theorem chosenValues_point (i : A.jets.pointVariables.α) :
    (chosenValues B q m k p hx b u (.inl (.inl i))).val = A.jets.embedding (A.jets.ordinary i) :=
  rfl

end Values

set_option maxHeartbeats 400000 in
/-- A single threshold works for all charts, embeddings, locations and
admissible exponents. The endpoint logarithms may vary on their compact
window. The output estimate uses exponent two. -/
theorem eventually_chosen_factorial (R : ℕ) {F : Type} [Field F] [NumberField F]
    (β θ : F) (hβ : β ≠ 0) (c : ℕ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ e s, B.admits e s →
      ∀ {S : MarkedWires.Shape} {h d : ℕ} {H : Ranks.Hodge h d R}
        (T W : FI) (a : HodgeData S H) (ι : a.jets.equationGenerators.α ↪ T.α),
      let A := onColumns T W a ι
      ∀ (p : Location A false) (hx : ∀ i, p.point i ≠ 0)
        (τ : F →ₐ[ℚ] ℂ) (u : ℂˣ) (z : Fin h → ℂ),
        p.theta = τ θ → p.inputScale = A.scales c →
        OrdinaryAt B k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding →
        ‖u.val‖ = Real.exp (-((k : ℝ) ^ s)) → (∀ j, ‖z j‖ ≤ (k : ℝ)) →
        let y := chosenValues B q m k p hx (Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)) u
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
    hn.eventually (eventually_ge_atTop (1 + Real.pi)),
    eventually_physical_slots B q m R β θ c hR] with k hk hC slots
  intro e s hadm S h d H T W a ι A p hx τ u z hθ hp ordinary hu hz y E
  let b := Units.mk0 (τ β) ((map_ne_zero τ).mpr hβ)
  obtain ⟨hcK, ht, check⟩ := slots e s hadm
  obtain ⟨hy, hj⟩ := check (V := A.jets.pointVariables) τ y
    (chosenValues_base B q m k p hx b u) ordinary (chosenValues_point B q m k p hx b u)
    rfl ((chosenValues_time B q m k p hx b u).trans hθ) hu rfl
  have htime : ‖p.theta‖ ≤ Real.exp ((k : ℝ) ^ s) ∧
      ‖p.theta⁻¹‖ ≤ Real.exp ((k : ℝ) ^ s) := by
    have hh := hy (.inr 0)
    rw [unitBound, Units.val_inv_eq_inv_val] at hh
    exact hh
  obtain ⟨hL, D, conv, price⟩ := chosen_torusAt_allowance (C := 1) p y z (.inr 2) (.inr 5)
    hc hp hcK ht hy hj htime hk hadm hC hz (by rw [one_mul])
  refine ⟨hL, D, conv, ?_⟩
  change D ≤ Real.exp (allowanceConstant (OutputJets.output a.jets.pointVariables)
    R (max 1 4) * (k : ℝ) ^ s) at price
  rwa [allowanceConstant_output] at price

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
