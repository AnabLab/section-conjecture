import SectionConjecture.LogBound.JointPlan.Centres.LogChangePrice
import SectionConjecture.LogBound.Coding.JetNormalization

/-!
# The scalar extension in logarithmic coordinates

In trrank 54–61 and 101–107, the endpoint variables of the matched
polynomials are a sublist of the independent torus coordinates used by
the scalar output. Use one period and one list of centres for both.
The horizontal logarithm jets in the location and the values of the
normalized logarithms at the centre are separate geometric inputs.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
  {a : HodgeData S H} {arc : Bool}

/-- The slots in the scalar polynomial occupied by the endpoint coordinates. -/
def HodgeData.endpointSlot (a : HodgeData S H) (j : Fin h) : a.outputVariables.α :=
  a.outputCoordinates (.inl (a.jets.torusAndLie (.inl j)))

namespace Extension

variable (b : Location a arc) (τ : ℂˣ) (y : a.outputVariables.α → ℂˣ)
  (L : a.outputVariables.α → ℂ)
  (u : ∀ i : Fin R, (Ambient.Space ℂ a.outputVariables.α (i.val + 1))ˣ)

/-- The extension at ordinary centres `y` with chosen normalized logarithms
`L` and the full multiplying germ `u` (trrank 101–139 and 220–227). -/
def ofTorus : Extension b where
  endpoint := L ∘ a.endpointSlot
  output := L
  same _ := rfl
  inputChange i := logChange i.val τ (fun j => some (y (a.endpointSlot j)))
  outputChange i := logChange i.val τ (fun j => some (y j))
  ramp := u

/-- On the endpoint subalgebra, the change in the scalar equation is
exactly the one in the matching equations (trrank 54–61). -/
theorem ofTorus_endpoint (i : Fin R) (x : Ambient.Space ℂ (Fin h) (i.val + 1)) :
    a.pointMap i ((b.relative i).endpoint ((ofTorus b τ y L u).inputChange i x)) =
      (ofTorus b τ y L u).outputChange i (a.pointMap i ((b.relative i).endpoint x)) := by
  refine logChange_reindex i.val τ (fun j => some (y j)) a.endpointSlot
    ((a.pointMap i).comp (b.relative i).endpoint) ?_ x
  intro j
  have he : (b.relative i).endpoint (Ambient.delta ℂ (Fin h) (i.val + 1) j) =
      Ambient.delta ℂ a.jets.pointVariables.α (i.val + 1) (a.jets.torusAndLie (.inl j)) :=
    aeval_X (fun k => Ambient.delta ℂ a.jets.pointVariables.α (i.val + 1)
      (a.jets.torusAndLie (.inl k))) j
  rw [AlgHom.comp_apply, he]
  exact aeval_X (fun k => Ambient.delta ℂ a.outputVariables.α (i.val + 1)
    (a.outputCoordinates (.inl k))) (a.jets.torusAndLie (.inl j))

/-- The two-sided estimate for the actual scalar extension. The conversion
bound can be enlarged to cover the time, the scales, the logarithm values
and the ramp, independently of the horizontal relative logarithms. -/
theorem ofTorus_conversion (b : Location a false) {K B : ℝ}
    (ht : unitBound K τ) (hy : ∀ j, unitBound K (y j))
    (hprice : ∀ i : Fin R, logChangePrice a.outputVariables.α i.val K ≤ B)
    (hinput : ∀ j, ‖b.inputScale j‖ ≤ B ∧ ‖(b.inputScale j)⁻¹‖ ≤ B)
    (htime : ‖b.theta‖ ≤ B ∧ ‖b.theta⁻¹‖ ≤ B)
    (houtput : ∀ j, ‖L j‖ ≤ B)
    (hramp : ∀ i, JetBound B (u i).val ∧ JetBound B (u i)⁻¹.val) :
    Conversion (ofTorus b τ y L u) B where
  input := hinput
  time := htime
  output := houtput
  ramp := hramp
  change i x hx := by
    have hz : ∀ j y', some (y j) = some y' → unitBound K y' := by
      rintro j y' he
      rw [← Option.some.inj he]
      exact hy j
    have he := logChange_bounds (z := fun j => some (y j)) ht hz hx
    exact ⟨he.1.mono (hprice i), he.2.mono (hprice i)⟩

end Extension

namespace FactorialColumns

variable {T W : FI} {ι : a.jets.equationGenerators.α ↪ T.α} {D J : ℕ}
  {y : Coding.OutputJets.output a.jets.pointVariables → ℂˣ}

/-- Use the entire factorial multiplier from the finite digit identity at
every order on the enlarged list (pocode 162–176). -/
def torusExtension (b : Location (onColumns T W a ι) arc) (τ : ℂˣ)
    (L : Coding.OutputJets.output a.jets.pointVariables → ℂ)
    (base : Coding.OutputJets.Base D J (fun j => (y j).val)) : Extension b :=
  Extension.ofTorus b τ y L fun i => base.unit R (i.val + 1)

/-- Sufficient inequalities for the conversion bound on the enlarged
columns. The multiplier and its inverse are controlled at all orders by
the same two estimates as in the finite transmission. -/
theorem torusExtension_conversion (b : Location (onColumns T W a ι) false) (τ : ℂˣ)
    (L : Coding.OutputJets.output a.jets.pointVariables → ℂ)
    (base : Coding.OutputJets.Base D J (fun j => (y j).val)) {K B : ℝ}
    (ht : unitBound K τ) (hy : ∀ j, unitBound K (y j))
    (hprice : ∀ i : Fin R, logChangePrice (Coding.OutputJets.output a.jets.pointVariables)
      i.val K ≤ B)
    (hinput : ∀ j, ‖b.inputScale j‖ ≤ B ∧ ‖(b.inputScale j)⁻¹‖ ≤ B)
    (htime : ‖b.theta‖ ≤ B ∧ ‖b.theta⁻¹‖ ≤ B)
    (houtput : ∀ j, ‖L j‖ ≤ B)
    (hforward : (R.factorial : ℝ) * (1 + ‖(y (.inr 2)).val‖) * (1 + J) ^ R ≤ B)
    (hinverse : ∀ i : Fin R, Coding.JetUnit.inversePrice (i.val + 1) (y (.inr 2)).val *
      (R : ℝ) ^ R ≤ B) :
    Conversion (torusExtension (y := y) b τ L base) B :=
  Extension.ofTorus_conversion (a := onColumns T W a ι) τ y L
    (fun i => base.unit R (i.val + 1)) b ht hy hprice hinput htime houtput
    (base.conversion (R := R) hforward hinverse)

/-- A common constant for logarithmic conversion, the full factorial
multiplier and its inverse. Only the list of variables and the cutoff
enter this constant. -/
def conversionConstant (V : FI) (R : ℕ) : ℝ :=
  max 1 (max (logChangeConstant (Coding.OutputJets.output V) R)
    (max (R.factorial * (2 : ℝ) ^ (R + 1)) ((R : ℝ) * R ^ R)))

private theorem forward_le {K : ℝ} (hK : 1 ≤ K) {x : ℂ} (hx : ‖x‖ ≤ K)
    (hJ : (J : ℝ) ≤ K) (R : ℕ) :
    (R.factorial : ℝ) * (1 + ‖x‖) * (1 + J) ^ R ≤
      (R.factorial * (2 : ℝ) ^ (R + 1)) * K ^ (R + 1) := by
  have hx' : 1 + ‖x‖ ≤ 2 * K := by linarith
  have hJ' : (1 : ℝ) + J ≤ 2 * K := by linarith
  calc
    _ ≤ (R.factorial : ℝ) * (2 * K) * (2 * K) ^ R := by gcongr
    _ = _ := by rw [mul_pow, pow_succ, pow_succ]; ring

private theorem inverse_le {K : ℝ} (hK : 1 ≤ K) {x : ℂ} (hx : ‖x⁻¹‖ ≤ K) (i : Fin R) :
    Coding.JetUnit.inversePrice (i.val + 1) x * (R : ℝ) ^ R ≤
      ((R : ℝ) * R ^ R) * K ^ (R + 1) := by
  have hK0 := zero_le_one.trans hK
  have hn : (↑(i.val + 1) : ℝ) ≤ R := by exact_mod_cast i.isLt
  have hs : (∑ l ∈ Finset.range (i.val + 1), ‖x⁻¹‖ ^ l) ≤ (R : ℝ) * K ^ R := by
    calc
      _ ≤ ∑ _l ∈ Finset.range (i.val + 1), K ^ R := by
        refine Finset.sum_le_sum fun l hl => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) hx l).trans (pow_le_pow_right₀ hK
          ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans i.isLt.le))
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        exact mul_le_mul_of_nonneg_right hn (pow_nonneg hK0 _)
  unfold Coding.JetUnit.inversePrice
  calc
    _ ≤ K * (R * K ^ R) * (R : ℝ) ^ R := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- A single bound on the scalar data gives a conversion estimate at
all active orders. The coefficient is independent of the location, the
input scales and the chosen values of the logarithms (trrank 185–227). -/
theorem torusExtension_bound (b : Location (onColumns T W a ι) false) (τ : ℂˣ)
    (L : Coding.OutputJets.output a.jets.pointVariables → ℂ)
    (base : Coding.OutputJets.Base D J (fun j => (y j).val)) {K : ℝ} (hK : 1 ≤ K)
    (ht : unitBound K τ) (hy : ∀ j, unitBound K (y j))
    (hinput : ∀ j, ‖b.inputScale j‖ ≤ K ∧ ‖(b.inputScale j)⁻¹‖ ≤ K)
    (htime : ‖b.theta‖ ≤ K ∧ ‖b.theta⁻¹‖ ≤ K)
    (houtput : ∀ j, ‖L j‖ ≤ K) :
    Conversion (torusExtension (y := y) b τ L base)
      (conversionConstant a.jets.pointVariables R * K ^ (R * R + 1)) := by
  let C := conversionConstant a.jets.pointVariables R
  have hc : 1 ≤ C := le_max_left _ _
  have hK0 := zero_le_one.trans hK
  have grow {c : ℝ} {n : ℕ} (h : c ≤ C) (hn : n ≤ R * R + 1) :
      c * K ^ n ≤ C * K ^ (R * R + 1) :=
    mul_le_mul h (pow_le_pow_right₀ hK hn) (pow_nonneg hK0 n) (zero_le_one.trans hc)
  have hk : K ≤ C * K ^ (R * R + 1) := by
    simpa only [one_mul, pow_one] using grow hc (Nat.succ_le_succ (Nat.zero_le (R * R)))
  have hj : (J : ℝ) ≤ K := by
    have e : (y (.inr 5)).val = J := base.factorial
    simpa only [e, Complex.norm_natCast] using (hy (.inr 5)).1
  refine torusExtension_conversion b τ L base ht hy ?_
    (fun j => ⟨(hinput j).1.trans hk, (hinput j).2.trans hk⟩)
    ⟨htime.1.trans hk, htime.2.trans hk⟩ (fun j => (houtput j).trans hk) ?_ ?_
  · intro i
    exact (logChangePrice_uniform _ R hK i).trans
      (grow (le_max_of_le_right (le_max_left _ _)) (Nat.le_succ _))
  · exact (forward_le hK (hy (.inr 2)).1 hj R).trans
      (grow (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
        (Nat.succ_le_succ (Nat.le_mul_self R)))
  · intro i
    have hx : ‖(y (.inr 2)).val⁻¹‖ ≤ K := by
      rw [← Units.val_inv_eq_inv_val]
      exact (hy (.inr 2)).2
    exact (inverse_le hK hx i).trans
      (grow (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
        (Nat.succ_le_succ (Nat.le_mul_self R)))

end FactorialColumns
end
end SectionConjecture.LogBound.JointPlan.Centres
