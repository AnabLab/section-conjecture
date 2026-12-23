import SectionConjecture.LogBound.MarkedSamples.Closed
import SectionConjecture.LogBound.RowTests.Parts

/-!
# The row parameters of one marked closed point

Proposition 12.1 (`prop:two`), (11.1), (12.2)–(12.3)
and §23.5. The exponent loss can be decreased after choosing
the closed points. The same unmarked degree and actual reduced
order work for all choices of the two row exponents.
-/

namespace SectionConjecture.LogBound.ReceiverCost

noncomputable section

open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.Arith (affineHeight affineHeight_nonneg)
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  (E : IntermediateField f.π.F ℂ_[p]) {δ : ℝ}

/-- The only conditions involving the exponent loss δ and the
fixed extension E. The integer t is the increase in the Kummer
exponent required for the chosen multiple. -/
structure Adequate (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (t i : ℕ) (δ : ℝ) : Prop where
  scale : 1 ≤ (r.round.k i : ℝ)
  degree : (r.degreeFactor E i : ℝ) ≤ (r.round.k i : ℝ) ^ δ
  order : ∀ hi : (r.increase t).feasible i,
    (r.round.k i : ℝ) ^ (r.window.lambda₀ - δ) ≤ ((r.increase t).tower i hi).D

/-- The loss need not be fixed at the time of the marking. -/
theorem adequate (t : ℕ) (ha : r.Affine) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, Adequate r E t i δ := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hk.eventually_ge_atTop 1, ha.loss E hδ,
    (r.increase t).quotient δ hδ] with i hs hd he
  exact ⟨hs, hd, he⟩

variable {E} {i M t : ℕ} {T : Tower} [NeZero T.n] {Z : r.Mark E i M T}
  {ρ : ℝ} {a : (r.affineGraph E i).model Z.B}

/-- Use the selected height, the conditioning exponent and the
reduced order, without changing the scale or passing to a new
sequence when a row is read. -/
def input (C : Z.Closed ρ a) (h : Adequate r E t i δ)
    {hi : (r.increase t).feasible i} (ht : T = (r.increase t).tower i hi)
    {α s : ℝ} (hα : r.window.admits α s) :
    RowCost.Input r.window.toBand (r.round.k i) δ where
  a := α
  s := s
  H := 1 + affineHeight (r.closedTuple E i Z.B C.sample.s) + Real.log (r.round.k i)
  ρ := ρ
  e := r.expense + δ
  m := T.D
  admitted := hα
  height := le_add_of_le_of_nonneg (le_add_of_nonneg_right (affineHeight_nonneg _))
    (Real.log_nonneg h.scale)
  positive := C.positive
  approximation := (div_le_iff₀' C.positive).mpr C.height
  sheets := add_le_add_left r.window.rank.le _
  reduced := by rw [ht]; exact h.order hi

end
end SectionConjecture.LogBound.ReceiverCost
