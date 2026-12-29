import SectionConjecture.LogBound.JointPlan.Centres.SampledFactorial

/-!
# Shutter at the terminal point of a physical leg

The two lists use the same output coordinates up to the junction.
Only the terminal arc replaces the shutter value by one. All point,
time, ramp and factorial coordinates are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open OAI.NumberTheory.Transcendence Groups Coding

variable {V : FI}

def terminalValues (arc : Bool) (y : OutputJets.output V → ℂˣ) :
    OutputJets.output V → ℂˣ
  | .inl i => y (.inl i)
  | .inr i => if i = 4 then (if arc then 1 else y (.inr i)) else y (.inr i)

theorem terminalValues_false (y : OutputJets.output V → ℂˣ) :
    terminalValues false y = y := by
  funext i
  cases i <;> simp [terminalValues]

theorem terminalValues_shutter (y : OutputJets.output V → ℂˣ) :
    terminalValues true y (.inr 4) = 1 := by
  simp [terminalValues]

theorem terminalValues_cases (arc : Bool) (y : OutputJets.output V → ℂˣ)
    (i : OutputJets.output V) :
    terminalValues arc y i = y i ∨ terminalValues arc y i = 1 := by
  rcases i with i | i
  · exact Or.inl rfl
  · by_cases h : i = 4 <;> cases arc <;> simp [terminalValues, h]

theorem terminalValues_base (arc : Bool) (y : OutputJets.output V → ℂˣ) {D J : ℕ}
    (base : OutputJets.Base D J (fun i => (y i).val)) :
    OutputJets.Base D J (fun i => (terminalValues arc y i).val) := by
  exact ⟨base.binary, base.ramp, base.denominator, base.factorial, base.positive⟩

theorem terminalValues_bound (arc : Bool) (y : OutputJets.output V → ℂˣ) {K : ℝ}
    (one : 1 ≤ K) (bound : ∀ i, unitBound K (y i)) :
    ∀ i, unitBound K (terminalValues arc y i) := by
  intro i
  rcases terminalValues_cases arc y i with he | he
  · rw [he]
    exact bound i
  · rw [he]
    simp [unitBound, one]

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
