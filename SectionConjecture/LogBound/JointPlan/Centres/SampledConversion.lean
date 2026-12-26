import SectionConjecture.LogBound.JointPlan.Centres.LogExtension
import SectionConjecture.LogBound.JointPlan.Centres.SampledLocations

/-!
# A conversion allowance at the sampled locations

Trrank 185–227 and pocode 162–176. Keep the original equation and input
labels of the retained chart. The normalized multiplier depends on two
slots of the output list, the ramp and the factorial. Its estimate and
the estimate for the scalar inputs are uniform in the chosen lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet Coding OAI.NumberTheory.Transcendence.Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {A : HodgeData S H} {arc : Bool} {a : ℕ}

/-- The same clearing integer is used on all point monomials and no
clearing is needed for the time powers. The reciprocal has norm at most one. -/
theorem HodgeData.scales_bound (A : HodgeData S H) (ha : 0 < a) (j : S.inputs.α) :
    ‖A.scales a j‖ ≤ (a : ℝ) ^ R ∧ ‖(A.scales a j)⁻¹‖ ≤ 1 := by
  rw [norm_inv, HodgeData.scales, Complex.norm_natCast]
  have h : 1 ≤ (a : ℝ) ^ R := one_le_pow₀ (by exact_mod_cast ha)
  cases A.jets.inputColumns j with
  | inl _ =>
    rw [SmallColumns.scale, Nat.cast_pow]
    exact ⟨le_rfl, inv_le_one_of_one_le₀ h⟩
  | inr _ =>
    rw [SmallColumns.scale, Nat.cast_one, inv_one]
    exact ⟨h, le_rfl⟩

namespace FactorialColumns

variable {σ : Type} (y : σ → ℂˣ) (u j : σ)

/-- The multiplier in the original output variables. -/
def rampAt (R m : ℕ) : (Ambient.Space ℂ σ m)ˣ :=
  JetUnit.ramp m R (fun i => (y i).val) (u := u) (j := j)
    (y u).ne_zero (y j).ne_zero
    (Units.mk0 (R.factorial : ℂ) (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'))

/-- At the two reserved slots this is precisely the multiplier of the code. -/
theorem rampAt_base {V : FI} (z : OutputJets.output V → ℂˣ) {D J : ℕ}
    (base : OutputJets.Base D J (fun i => (z i).val)) (R m : ℕ) :
    rampAt z (.inr 2) (.inr 5) R m = base.unit R m := rfl

/-- The constant is independent of the centre and of the values in the slots. -/
def slotConstant (σ : Type) [Finite σ] (R : ℕ) : ℝ :=
  max 1 (max (logChangeConstant σ R)
    (max (R.factorial * (2 : ℝ) ^ (R + 1)) ((R : ℝ) * R ^ R)))

theorem slotConstant_output (V : FI) (R : ℕ) :
    slotConstant (OutputJets.output V) R = conversionConstant V R := rfl

private theorem inversePrice_at {x : ℂ} {K : ℝ} (hK : 1 ≤ K) (hx : ‖x⁻¹‖ ≤ K)
    (i : Fin R) : JetUnit.inversePrice (i.val + 1) x ≤ (R : ℝ) * K ^ (R + 1) := by
  have hn : (↑(i.val + 1) : ℝ) ≤ R := by exact_mod_cast i.isLt
  have hK0 := zero_le_one.trans hK
  have hs : (∑ l ∈ Finset.range (i.val + 1), ‖x⁻¹‖ ^ l) ≤ (R : ℝ) * K ^ R := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (i.val + 1), K ^ R := by
        refine Finset.sum_le_sum fun l hl => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) hx l).trans
          (pow_le_pow_right₀ hK ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans i.isLt.le))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        exact mul_le_mul_of_nonneg_right hn (pow_nonneg hK0 _)
  unfold JetUnit.inversePrice
  refine (mul_le_mul hx hs (by positivity) hK0).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

variable [Finite σ] {K : ℝ}

/-- Pay for the two full unit germs at every active order. The last
coordinate only needs norm at least one, as for a positive factorial. -/
theorem rampAt_bound (hK : 1 ≤ K) (hy : ∀ t, unitBound K (y t)) (hj : 1 ≤ ‖(y j).val‖)
    (i : Fin R) :
    let B := slotConstant σ R * K ^ (R * R + 1)
    let r := rampAt y u j R (i.val + 1)
    JetBound B r.val ∧ JetBound B r⁻¹.val := by
  have hK0 := zero_le_one.trans hK
  have hc : 1 ≤ slotConstant σ R := le_max_left _ _
  have grow {c : ℝ} (h : c ≤ slotConstant σ R) :
      c * K ^ (R + 1) ≤ slotConstant σ R * K ^ (R * R + 1) :=
    mul_le_mul h (pow_le_pow_right₀ hK (Nat.succ_le_succ (Nat.le_mul_self R)))
      (pow_nonneg hK0 _) (zero_le_one.trans hc)
  have hn : (↑(i.val + 1) : ℝ) ≤ R := by exact_mod_cast i.isLt
  refine JetUnit.ramp_jet _ _ _ _ _ _ hj ?_ ?_
  · simp only [Units.val_mk0, Complex.norm_natCast]
    have h1 (l : σ) : 1 + ‖(y l).val‖ ≤ 2 * K := by linarith [(hy l).1]
    refine le_trans ?_ (grow (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    calc
      _ ≤ (R.factorial : ℝ) * (2 * K) * (2 * K) ^ R := by gcongr <;> exact h1 _
      _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring
  · simp only [Units.val_mk0, norm_inv, Complex.norm_natCast]
    have hfac : (R.factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos R)
    have hx : ‖(y u).val⁻¹‖ ≤ K := by
      rw [← Units.val_inv_eq_inv_val]
      exact (hy u).2
    refine le_trans ?_ (grow (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    calc
      _ ≤ ((R : ℝ) * K ^ (R + 1)) * R ^ R :=
        mul_le_mul ((mul_le_of_le_one_left (JetUnit.inversePrice_nonneg _ _) hfac).trans
          (inversePrice_at hK hx i))
          (pow_le_pow_left₀ (by positivity) hn R) (by positivity) (by positivity)
      _ = _ := by ring

/-- Use the output coordinates already present on this lift. In
particular, the location and its logarithm jets are unchanged. -/
def torusAt (p : Location A arc) (τ : ℂˣ) (z : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ) (u j : A.outputVariables.α) : Extension p :=
  Extension.ofTorus p τ z L fun i => rampAt z u j R (i.val + 1)

/-- A bound on the integer a suffices even though each point column
is multiplied by a^R. The output constant and exponent agree with
the factorial-column estimate on the enlarged list. -/
theorem torusAt_bound (p : Location A false) (τ : ℂˣ) (z : A.outputVariables.α → ℂˣ)
    (L : A.outputVariables.α → ℂ) (u j : A.outputVariables.α)
    (ha : 0 < a) (hp : p.inputScale = A.scales a)
    (haK : (a : ℝ) ≤ K) (ht : unitBound K τ) (hz : ∀ t, unitBound K (z t))
    (hj : 1 ≤ ‖(z j).val‖) (htime : ‖p.theta‖ ≤ K ∧ ‖p.theta⁻¹‖ ≤ K)
    (houtput : ∀ t, ‖L t‖ ≤ K) :
    Conversion (torusAt p τ z L u j) (slotConstant A.outputVariables.α R * K ^ (R * R + 1)) := by
  let C := slotConstant A.outputVariables.α R
  have hc : 1 ≤ C := le_max_left _ _
  have hK : 1 ≤ K := le_trans (by exact_mod_cast ha : (1 : ℝ) ≤ a) haK
  have hK0 := zero_le_one.trans hK
  have grow {c : ℝ} {m : ℕ} (h : c ≤ C) (hm : m ≤ R * R + 1) :
      c * K ^ m ≤ C * K ^ (R * R + 1) :=
    mul_le_mul h (pow_le_pow_right₀ hK hm) (pow_nonneg hK0 m) (zero_le_one.trans hc)
  have hk : K ≤ C * K ^ (R * R + 1) := by
    simpa only [one_mul, pow_one] using grow hc (Nat.succ_le_succ (Nat.zero_le (R * R)))
  refine Extension.ofTorus_conversion τ z L _ p ht hz ?_ ?_
    ⟨htime.1.trans hk, htime.2.trans hk⟩ (fun t => (houtput t).trans hk)
    (rampAt_bound z u j hK hz hj)
  · intro i
    exact (logChangePrice_uniform _ R hK i).trans
      (grow (le_max_of_le_right (le_max_left _ _)) (Nat.le_succ _))
  · intro t
    rw [hp]
    obtain ⟨hf, hi⟩ := A.scales_bound ha t
    refine ⟨hf.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) haK R).trans ?_),
      hi.trans (hK.trans hk)⟩
    simpa only [one_mul] using grow hc ((Nat.le_mul_self R).trans (Nat.le_succ _))

end FactorialColumns
end
end SectionConjecture.LogBound.JointPlan.Centres
