import SectionConjecture.LogBound.SeedEstimates.StationaryColumns
import SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

/-!
# The full scalar input before taking the top quotient

Trperiod 1253–1255, trrank 46–62 and 75–116, trcal 104–125.
Each scalar label receives its own integral symmetric power. The two
occurrences of a shared label have identical inputs and separate places
on the page. The rank-one quotients are read only after seating.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open SeedEstimates
open CircleSeed MarkedWires Grid Groups JointPlan
open scoped Grid Alphabet

namespace SeedEstimates.ScalarColumns

/-- The integral panel of Sym^(2a) H¹(a) at one occurrence. -/
abbrev fullBlock (a : ℕ) : FI := FI.of (Fin (2 * a + 1))

variable (S : Type) [Finite S] (Z : Systems) (a : (ActiveRegister.scalar Z).α → ℕ)

/-- Both the booked page and the invoice use the full input at each label.
No equivalence with the scalar output register is needed for the input. -/
abbrev fullFormats : ScalarFormats where
  Z := S
  page _ := ⟨(ActiveRegister.scalar Z).α, fun j => (fullBlock (a j)).α⟩
  B _ := (ActiveRegister.scalar Z).α
  ι _ j := (fullBlock (a j)).α
  temp _ := GridInputs.cap

/-- The rank paid before the menu is issued includes both copies of the
shared inputs, with all the columns in each copy. -/
theorem full_rank (s : S) :
    (fullFormats S Z a).rankBound s = ∑ j, (2 * a j + 1) := by
  change (∑ j : (ActiveRegister.scalar Z).α, Nat.card (Fin (2 * a j + 1))) = _
  simp

end SeedEstimates.ScalarColumns

namespace JointPlan.Centres.FactorialColumns

variable (V T W : FI) (h d R : ℕ)

local notation "Z₀" => systems V T W h d R

/-- The shift on the duplicate coefficients uses the degree of the
coefficient monomial. The individual X and N inputs have degree zero
regardless of their multipliers. Output monomials use their own degree. -/
def longPower : ((Z₀).duplicate.α ⊕ (Z₀).equations.α) ⊕ (Z₀).shape.shared.α → ℕ
  | .inl (.inl z) => R + z.2.degree
  | .inl (.inr _) => R
  | .inr (.inl _) => R
  | .inr (.inr (.inl _)) => R
  | .inr (.inr (.inr (.inl _))) => R
  | .inr (.inr (.inr (.inr z))) => z.val.degree

/-- Use the same power for both occurrences of a shared source. -/
def scalarPower : (ActiveRegister.scalar Z₀).α → ℕ :=
  ScalarColumns.repeated (Z := Z₀) (longPower V T W h d R)

theorem shared_power (j : (Z₀).shape.shared.α) :
    scalarPower V T W h d R (.inr j) = scalarPower V T W h d R (.inl (.inr j)) := rfl

end JointPlan.Centres.FactorialColumns

end
end SectionConjecture.LogBound
