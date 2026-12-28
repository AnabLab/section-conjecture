import SectionConjecture.LogBound.PriceChange.ReservationMenus

/-!
# Paying for a selected reading

Trchoice 371–425. One bound covers the temperature, dimension and
two gate allowances, with the terminal allowance kept separate.
Both branches retain the plan and the reference leaf that produced
the issued arithmetic design.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills.Menus

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds OperandLetters PriceChange

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} {p : ScalarBills R s}
    {depth time : ℕ} {T₀ : ℝ} (m : p.Menus depth time T₀)

/-- Data for the `plan`, `pick` and `cost` arguments of `preparedPanel`. -/
structure Entry (ν : Request h d) (l : Choices v s) (j : Test) where
  index : v.Z × s.Z
  I : Type
  widths : I → List ℝ
  plan : PairPlan (p.input index).moving (p.input index).scalar widths m.E m.E (δ / 100 / 4)
  pick : I
  cost : widths pick = (p.input index).widths depth time R.J j ()
  design : plan.design pick = (m.templates (ν, l)).reading j
  bound : plan.Bounds T₀ m.N

/-- The four ordinary entries share the same plan definitionally. -/
def entry (ν : Request h d) (l : Choices v s) (j : Test) : m.Entry ν l j := by
  by_cases hj : j = .H
  · subst j
    exact ⟨l.2, Unit, _, m.arc ν l, (), rfl, rfl, (m.bound ν l).2⟩
  · exact ⟨l.1, Ordinary, _, m.main ν l, ⟨j, hj⟩, rfl,
      (PairPlan.ordinary (m.main ν l) (m.arc ν l) ⟨j, hj⟩).symm, (m.bound ν l).1⟩

/-- A common bound on all preparations, independent of the number
of addresses using any one of them. -/
def ceiling (R₀ : ℝ) : ℝ :=
  let _ := Fintype.ofFinite (v.Z × s.Z)
  max m.N (Set.finite_range (fun l =>
    10 * gateAllowance (p.input l).moving + 5 * gateAllowance (p.input l).scalar + R₀)).bddAbove.choose

variable {m}

/-- The three format inequalities used by `reset_sources`. -/
theorem Entry.paid {ν : Request h d} {l : Choices v s} {j : Test}
    (e : m.Entry ν l j) {R₀ F : ℝ} (le : m.ceiling R₀ ≤ F) :
    e.plan.T ≤ F ∧
    8 * (((1 + 2 ^ e.plan.q) * (m.E + m.E) : ℕ) + 1 : ℝ) + 2 ≤ F ∧
    10 * gateAllowance (p.input e.index).moving +
      5 * gateAllowance (p.input e.index).scalar + R₀ ≤ F := by
  let _ := Fintype.ofFinite (v.Z × s.Z)
  have hn : (m.N : ℝ) ≤ F := (le_max_left _ _).trans le
  refine ⟨e.bound.temperature.trans hn, e.bound.size.trans hn, ?_⟩
  exact ((Set.finite_range (fun l =>
    10 * gateAllowance (p.input l).moving +
      5 * gateAllowance (p.input l).scalar + R₀)).bddAbove.choose_spec (Set.mem_range_self e.index)).trans
    ((le_max_right _ _).trans le)

end
end SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills.Menus
