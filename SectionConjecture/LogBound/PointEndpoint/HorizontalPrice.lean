import SectionConjecture.LogBound.PointEndpoint.Restriction

/-!
# The endpoint price when the cusp and σ remain in the wire

Trmark 386–425. Charge the positive degrees on the original base
coordinates before making the wire substitution. This includes σ.
The root order and slope at the cusp never enter the charge, since
horizontal Taylor series have cusp exponent zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Real
open PointRoots MovingGates LocalSplitting MarkedCharts
open scoped Classical

variable {S : Bottom} (W : Coords S) (M : MarkedChart S) (v : Emb qbar)

/-- Changing root orders and slopes is harmless when the depth on
the actual support only increases. -/
private theorem deepen {J : Type} [Fintype J] {e e' : J → ℕ+}
    {w : Option Nat.Primes} {σ : qbar →+* completedAt w} {h h' : J → ℝ}
    {b : ℝ} {f : Puiseux J qbar} (H : Bill e w σ h 0 b f)
    (le : ∀ i ∈ f.support, depth e h i ≤ depth e' h' i) :
    Bill e' w σ h' 0 b f := by
  have fee (i : J → ℤ) : fiberCost e' 0 w σ h' (box f) i ≤ fiberCost e 0 w σ h (box f) i := by
    rw [fiberCost_box, fiberCost_box, add_zero]
    by_cases hi : f.coeff i = 0
    · simp [hi]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (le i hi))) (norm_nonneg _)
  exact ⟨H.quote.pole, fun i => (fee i).trans (H.quote.bulk.single i),
    fun hw t => (Finset.sum_le_sum (fun i _ => fee i)).trans (H.quote.bulk.range hw t)⟩

/-- The geometric sum is on the original chart with all orders one. -/
def horizontalSlope (N : ℕ) (a : ℝ) : ℝ :=
  3 * a + infinity v.base +
    (v.arch (geo (fun _ : W.Var => 1) (fun _ => 1)) + 10 * wild v.base N)

private theorem unit_delta (c : S.A) (N : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ i : W.Var → ℤ, v.abv ((W.baseSeries M.q c).coeff i) ≤
      exp (a * (1 + ∑ j, (i (some j) : ℝ))))
    {h : W.Var → ℝ} (hh : ∀ j, horizontalSlope W v N a ≤ h (some j)) :
    Bill (rootOrders M W) v.base v.cHom h 0 (-a - 10 * wild v.base N)
      (delta (W.baseSeries M.q c)) := by
  let f := W.baseSeries M.q c
  let E := fun _ : W.Var => (1 : ℕ+)
  let g := v.arch (geo E (fun _ => 1))
  let b := 10 * wild v.base N
  let L := 3 * a + (g + b)
  have hg : 0 ≤ g := v.arch_nonneg (geo_nonneg _ (fun _ => one_pos))
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (wild_nonneg _ _)
  have adm (i : W.Var → ℤ) (hi : i ∈ (delta f).support) :
      i ∈ f.support ∧ 0 ≤ i ∧ i none = 0 ∧ 1 ≤ ∑ j, (i (some j) : ℝ) := by
    have ne : i ≠ 0 := fun e => hi (e.symm ▸ delta_zero f)
    have hf : i ∈ f.support := by rwa [HahnSeries.mem_support, ← delta_coeff f ne]
    obtain ⟨hp, h0⟩ := baseSeries_support W M.q c i hf
    refine ⟨hf, hp, h0, ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    cases j with
    | none => exact (hj h0).elim
    | some j =>
      have hj' : 1 ≤ i (some j) := by
        have h₀ : 0 ≤ i (some j) := hp _
        change i (some j) ≠ 0 at hj
        omega
      exact (show (1 : ℝ) ≤ i (some j) by exact_mod_cast hj').trans
        (Finset.single_le_sum (f := fun j => (i (some j) : ℝ))
          (fun k _ => by exact_mod_cast hp (some k)) (Finset.mem_univ j))
  have h₀ : Bill E v.base v.cHom (fun _ => L + infinity v.base) 0
      (-a - b - g + g) (delta f) := by
    refine bill_of_coeff _ v 0 (show 0 ≤ L by unfold L; positivity) le_rfl ?_ ?_
    · intro i hi
      simpa using (adm i hi).2.1
    · intro i hi
      have ne : i ≠ 0 := fun e => hi (e.symm ▸ delta_zero f)
      rw [delta_coeff f ne, add_zero]
      refine (ht i).trans (exp_le_exp.mpr ?_)
      obtain ⟨_, _, h0, h1⟩ := adm i hi
      have hd : depth E (fun _ => L) i = L * ∑ j, (i (some j) : ℝ) := by
        simp [Puiseux.depth, E, Fintype.sum_option, h0, Finset.mul_sum]
      rw [hd]
      have aux := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * a + g + b by positivity)
      unfold L
      linarith
  rw [sub_add_cancel] at h₀
  refine deepen h₀ ?_
  intro i hi
  obtain ⟨_, hp, h0, _⟩ := adm i hi
  rw [Puiseux.depth, Puiseux.depth, Fintype.sum_option, Fintype.sum_option]
  simp only [h0, Int.cast_zero, mul_zero, zero_add]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by exact_mod_cast hp (some j))
  change (L + infinity v.base) / ((1 : ℕ) : ℝ) ≤ h (some j) / ((1 : ℕ) : ℝ)
  rw [Nat.cast_one, div_one, div_one]
  refine le_trans (le_of_eq ?_) (hh j)
  unfold L g b E horizontalSlope
  ring

/-- A single finite list and multiplier for this unit, independent of
the marking, root orders, place, displacement substitution and level.
Include the inverse unit itself for the price of the constant term. -/
theorem horizontal_unit [DecidableEq S.A] (c : S.Aˣ) :
    ∃ (B : ℝ) (T : Finset S.A), 0 ≤ B ∧
    ∀ (M : MarkedChart S) (v : Emb qbar) (N : ℕ) {J : Type} [Fintype J] [DecidableEq J]
      (s : Subst W.Var J qbar) (w : Ink W.Var) (w' : Ink J) (e : J → ℕ+),
      s.Fits (rootOrders M W) e none w w' →
      (∀ j, horizontalSlope W v N (B * start T M.q v) ≤ w.h v (some j)) →
      Bill e v.base v.cHom (w'.h v) 0 (-10 * wild v.base N)
        (relative (s.run (W.baseSeries M.q c))) := by
  obtain ⟨B, T, hB, hT⟩ := taylor_bound W c
  let d : S.A := ↑(c⁻¹)
  let A := T ∪ {d}
  refine ⟨B + 1, A, by positivity, ?_⟩
  intro M v N J _ _ s w w' e fit hh
  let a := (B + 1) * start A M.q v
  have ha : 0 ≤ a := mul_nonneg (by positivity) start_nn
  have hx : B * start T M.q v ≤ a :=
    mul_le_mul (by linarith) (start_mono Finset.subset_union_left) start_nn (by positivity)
  have H := unit_delta W M v c N ha (h := w.h v) (by
    intro i
    by_cases hi : i ∈ (W.baseSeries M.q c).support
    · have hp := (baseSeries_support W M.q c i hi).1
      exact (hT M v i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx
        (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => by exact_mod_cast hp (some j)))))
    · rw [HahnSeries.mem_support, not_ne_iff] at hi
      rw [hi, map_zero]
      exact (exp_pos _).le) hh
  have hr := s.bill_run (m := 0) fit.root_kept fit.root_moved (fit.slope_kept v)
    (fun _ _ => rfl) (fit.pays v) H
  rw [map_zero] at hr
  have hc : (W.baseSeries M.q c).coeff 0 = M.q c := baseSeries_coeff_zero _ _ _
  have hd : M.q d = (M.q c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, show d * (c : S.A) = 1 from c.inv_mul, map_one]
  have hinv : ‖v.cHom (M.q c)⁻¹‖ ≤ exp a := by
    rw [← hd]
    refine (toll_value v (M.q d)).trans (exp_le_exp.mpr ?_)
    exact (start_here d).trans ((start_mono (show ({d} : Finset S.A) ⊆ A from
      Finset.subset_union_right)).trans (le_mul_of_one_le_left start_nn (by linarith)))
  rw [relative, coeff_run_zero, hc, delta_run]
  have ht := (bill_C (e := e) (h := w'.h v) (σ := v.cHom) hinv).mul hr
  rw [add_zero] at ht
  exact ht.mono_b (by linarith)

end SectionConjecture.LogBound.PointEndpoint
