import SectionConjecture.LogBound.PointEndpoint.HorizontalPrice
import SectionConjecture.LogBound.MovingGates.RouteBudget

/-!
# Price the horizontal units and the marked route together

Trchoice 34–60 and trmark 386–425. Fix the functions and the route
before the level. One original slope pays for the vertex markings
and every normalized unit, under every fitting substitution.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open MovingGates MarkedCharts
open CompositeHeights (Airy budget_base)

variable {S : Bottom} {I L : Type} (W : Coords S) (M : MarkedChart S)
    (N : ℕ) (c : I → S.Aˣ)

/-- Only the horizontal units, before any extra sampling variables
or restriction to a coefficient field. -/
def PaidUnits (w : Ink W.Var) : Prop :=
  ∀ (v : Emb qbar) {J : Type} [Fintype J] [DecidableEq J]
    (s : Subst W.Var J qbar) (w' : Ink J) (e : J → ℕ+),
    s.Fits (rootOrders M W) e none w w' →
    ∀ i, Bill e v.base v.cHom (w'.h v) 0 (-10 * wild v.base N)
      (relative (s.run (W.baseSeries M.q (c i))))

/-- Charge each original coordinate once, independently of the
number of vertices, occurrences of a name and sheets of the cover. -/
def unitCost (B : ℝ) (T : Finset S.A) : ℝ :=
  3 * (B * (1 + ∑ y ∈ T, height (M.q y))) + 1 +
    (geo (fun _ : W.Var => 1) (fun _ => 1) + 10 * (1 + log N))

theorem unit_budget {B : ℝ} (hB : 0 ≤ B) (T : Finset S.A) :
    Emb.Budget (fun v => horizontalSlope W v N (B * start T M.q v)) (unitCost W M N B T) := by
  have hb : Emb.Budget (start T M.q) (1 + ∑ y ∈ T, height (M.q y)) :=
    (Emb.budget_arch zero_le_one).add (.sum fun _ _ => budget_toll _)
  have hw := budget_base (fun v => wild v N) (fun _ => wild_nonneg ..)
    (LocalEstimates.Facet.hasSum_wild N)
  exact (((hb.mul hB).mul (by norm_num : (0:ℝ) ≤ 3)).add (Emb.budget_arch zero_le_one)).add
    ((Emb.budget_arch (geo_nonneg _ (fun _ => one_pos))).add
      (hw.mul (by norm_num : (0:ℝ) ≤ 10)))

private theorem lit_larger {r : Route S L} {γ : r.Markings M W} {w w' : Ink W.Var}
    (h : Lit w r γ) (hs : ∀ v, w.s v ≤ w'.s v) (hh : ∀ v, w.h v ≤ w'.h v) : Lit w' r γ := by
  intro i
  obtain ⟨hx, t, h₁, h₂⟩ := h i
  refine ⟨fun v => (hx v).mono (hh v) (w'.nn v) le_rfl (hs v), t, h₁, fun y => ?_⟩
  obtain ⟨p, o, ho⟩ := h₂ y
  exact ⟨p, o, fun v j => (ho v j).mono (hh v) (w'.nn v) le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hs v) (Nat.cast_nonneg j)))⟩

/-- Select both prices on one chart at all addresses, including
when there are no unit coordinates. -/
theorem lit_with_units [Fintype I] [DecidableEq S.A] (r : Route S L) :
    ∃ (K : ℝ) (T : Finset S.A) (B : ℝ) (P : Finset S.A), 1 ≤ K ∧ 0 ≤ B ∧
    ∀ (M : MarkedChart S), r.Fit M → ∀ N : ℕ, ∃ w : Ink W.Var,
      Emb.Budget w.s.val (K * routeCost r T M + unitCost W M N B P) ∧
      (∀ v j, w.h v j = w.s v) ∧
      (∀ γ : r.Markings M W, Lit w r γ) ∧ PaidUnits W M N c w := by
  obtain ⟨K, T, hk, hw⟩ := lit_route_budget W r
  choose B P hb hp using fun i => horizontal_unit W (c i)
  let A := ∑ i, B i
  let Q := Finset.univ.biUnion P
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => hb i
  refine ⟨K, T, A, Q, hk, ha, fun M hM N => ?_⟩
  obtain ⟨w, hw, _, ht⟩ := hw M hM
  have budget := unit_budget W M N ha Q
  let F : Airy qbar :=
    ⟨fun v => horizontalSlope W v N (A * start Q M.q v), budget.nonneg, budget.light⟩
  let a : Airy qbar := w.s + F
  have le (v) : w.s v ≤ a v := le_add_of_nonneg_right (F.nonneg v)
  let w' : Ink W.Var := ⟨a, fun v _ => a v, fun v _ => a.nonneg v, fun _ _ => le_rfl,
    fun v => (w.lamp v).trans (le v)⟩
  refine ⟨w', hw.add budget, fun _ _ => rfl, fun γ => lit_larger W M (ht γ)
    le (fun v j => (w.hs v j).trans (le v)), ?_⟩
  intro v J _ _ s w'' e fits i
  apply hp i M v N s w' w'' e fits
  intro j
  have hB : B i ≤ A := Finset.single_le_sum (fun i _ => hb i) (Finset.mem_univ i)
  have hQ : start (P i) M.q v ≤ start Q M.q v :=
    start_mono (Finset.subset_biUnion_of_mem P (Finset.mem_univ i))
  refine le_trans ?_ (show F v ≤ w'.h v (some j) from le_add_of_nonneg_left (w.s.nonneg v))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul hB hQ start_nn ha) (by norm_num : (0:ℝ) ≤ 3)) le_rfl) le_rfl

end SectionConjecture.LogBound.PointEndpoint
