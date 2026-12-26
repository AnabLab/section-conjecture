import SectionConjecture.LogBound.PhysicalRatios.Ratios
import SectionConjecture.LogBound.PhysicalRatios.Support

/-!
# The ramp coordinate after collecting equal monomials

Pocode 148–193 and Proof-OrdinaryRun §3. Carry the pointwise
exponent bounds through specialization to the physical variables
and the relabelling of those variables. Use the same ramp index
for the two shutters and the shared list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters Polylogarithm
open RegisterMatch FinalReturns MvPolynomial Coding Coding.OutputJets PhysicalRatios Scales
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} (T : PhysicalTape V z I)
  {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ}

/-- The ramp slot, independent of the choice of step. -/
def rampIndex : z.model.Q := T.coord (.inr 2)

/-- The time slot, which carries a monomial root in the arc calculation. -/
def timeIndex : z.model.Q := T.coord (.inr 0)

theorem time_ne_ramp : T.timeIndex ≠ T.rampIndex := by
  intro h
  have he : (0 : Fin 6) = 2 := Sum.inr.inj (T.coord.injective h)
  exact (by decide : (0 : Fin 6) ≠ 2) he

/-- Ratios in the coordinate system of the polylogarithm shape. -/
def rates (r : output V → ℝ) : z.model.Q → ℝ := r ∘ T.coord.symm

/-- Simultaneous exponent hypotheses before collecting terms. -/
structure Bounds (B : Band) (k : ℝ) (r r₁ r₂ : output V → ℝ) : Prop where
  shared : ∀ j, ∀ m ∈ (T.shared j).support, Within B k r m
  first : ∀ j, ∀ m ∈ (T.first j).support, Within B k r₁ m
  second : ∀ j, ∀ m ∈ (T.second j).support, Within B k r₂ m

/-- A bound for one physical exponent, including its positive ramp degree. -/
def Controlled (B : Band) (k : ℝ) (r : output V → ℝ) (a : z.model.Q →₀ ℕ) : Prop :=
  0 < a T.rampIndex ∧ a T.rampIndex ≤ ⌈k ^ (4 * B.upper)⌉₊ ∧
    ∀ j, (a j : ℝ) ≤ a T.rampIndex * T.rates r j

theorem controlled {a : z.model.Q →₀ ℕ} {u : IntegerEncodingPolynomial (arity V)}
    (h : ∀ m ∈ u.support, Within B k r m) (ha : a ∈ (T.weight u).support) :
    T.Controlled B k r a := by
  obtain ⟨m, hm, rfl, _⟩ := T.origin (u := u) ha
  obtain ⟨hu, hK, hj⟩ := h m hm
  have he (j : output V) :
      (restrict V m).mapDomain T.coord (T.coord j) = restrict V m j :=
    Finsupp.mapDomain_apply_of_injective T.coord.injective _ _
  unfold Controlled rampIndex
  rw [he]
  refine ⟨hu, hK, fun j => ?_⟩
  obtain ⟨x, rfl⟩ := T.coord.surjective j
  rw [he, rates, Function.comp_apply, Equiv.symm_apply_apply]
  exact hj x

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
