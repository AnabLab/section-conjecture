import SectionConjecture.LogBound.ReceiverCost.Event
import SectionConjecture.LogBound.ReceiverCost.Parameters

/-!
# Cost of an actual receiver on the chosen closed point

Proposition 12.1 (`prop:two`), (12.3) and (23.1).
Work on exactly the event witnessing the local marked equations.
Only its probability is needed for the row account.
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

open MeasureTheory OAI.NumberTheory.Transcendence.PeriodBounds
open ExactCosts OAI.NumberTheory.Transcendence.Arith
open scoped OAI.NumberTheory.Transcendence.PeriodBounds.EmbeddingLaw

variable {E} {i M t : ℕ} {T : Tower} [NeZero T.n] {Z : r.Mark E i M T}
  {ρ : ℝ} {a : (r.affineGraph E i).model Z.B}
  (C : Z.Closed ρ a)
  [Algebra f.π.F C.sample.s.L] [IsScalarTower f.π.F (Stages.fixedField f E) C.sample.s.L]
  {r₀ : C.sample.R.reps → f.π.A.Point ℂ_[p]}
  (R : C.sample.Readings Z.points r₀ (r.degreeFactor E i) (r.round.k i) r.expense)
  (w : Records (2 * f.π.a) T.D) (ν : Fin (2 * f.π.a) → ℤ)

/-- Restriction of a receiver over the shifted grid to the
chosen finite field. All embeddings with the prescribed record
are allowed. -/
def received (hk : 1 < (r.round.k i : ℝ)) :
    Event (sky C.sample.s.L (some ⟨p, Fact.out⟩)) where
  set := R.event w ν
  measurable := (R.event w ν).toFinite.measurableSet
  pos := by
    rw [fraction]
    obtain ⟨d, hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hk).eventually_ge_atTop
      (r.degreeFactor E i : ℝ)).exists
    have h := R.cost w ν d (by rw [Real.rpow_natCast]; exact hd)
    exact lt_of_lt_of_le (div_pos C.positive (Real.rpow_pos_of_pos Z.positive _)) h

/-- The loss for the one chosen alternative, with no factor for
the number of alternatives or the number of other requests.
The same event works for every admissible pair of exponents. -/
theorem received_le (hk : 1 < (r.round.k i : ℝ))
    (h : Adequate r E t i δ)
    {hi : (r.increase t).feasible i} (ht : T = (r.increase t).tower i hi)
    {α s : ℝ} (hα : r.window.admits α s) :
    (received C R w ν hk).loss ≤ RowTests.density (input C h ht hα) .common := by
  have hl := R.cost w ν δ h.degree
  have hp := Real.rpow_pos_of_pos Z.positive (r.expense + δ)
  exact (received C R w ν hk).loss_le C.positive hp
    (by rw [fraction]; exact hl)

end
end SectionConjecture.LogBound.ReceiverCost
