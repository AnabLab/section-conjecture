import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.MetricSpace.ProperSpace

namespace SectionConjecture.Standard

open Filter
open scoped Topology

/-- If every finitely generated subalgebra admits specialization to the base
field, a proper normed base field is the residue field of a valuation ring of
the extension. This is the compactness step in Koenigsmann's construction of
a rational place (arXiv:math/0305226, Proposition 2.4(2)). -/
theorem exists_rational_valuation_of_specializations {k E : Type*}
    [NormedField k] [ProperSpace k] [Field E] [Algebra k E]
    (h : ∀ S : Finset E, Nonempty (Algebra.adjoin k (↑S : Set E) →ₐ[k] k)) :
    ∃ V : ValuationSubring E, (∀ a : k, algebraMap k E a ∈ V) ∧
      ∀ x ∈ V, ∃ a : k, x - algebraMap k E a ∈ V.nonunits := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset E))
  have hU : (U : Filter (Finset E)) ≤ atTop := Ultrafilter.of_le _
  let f (S : Finset E) := Classical.choice (h S)
  let eval (x : E) (S : Finset E) : k :=
    if hx : x ∈ Algebra.adjoin k (↑S : Set E) then f S ⟨x, hx⟩ else 0
  have eval_eq (S : Finset E) {x : E} (hx : x ∈ Algebra.adjoin k (↑S : Set E)) :
      eval x S = f S ⟨x, hx⟩ := dite_eq_left hx
  have hadj (x : E) : ∀ᶠ S : Finset E in (U : Filter (Finset E)),
      x ∈ Algebra.adjoin k (↑S : Set E) :=
    hU ((eventually_finset_mem_atTop x).mono fun _ hx ↦ Algebra.subset_adjoin hx)
  have eval_const (a : k) (S : Finset E) : eval (algebraMap k E a) S = a := by
    rw [eval_eq S ((Algebra.adjoin k (↑S : Set E)).algebraMap_mem a)]
    exact (f S).commutes a
  have eval_zero (S : Finset E) : eval 0 S = 0 := by
    simpa only [map_zero] using eval_const 0 S
  have eval_one (S : Finset E) : eval 1 S = 1 := by
    simpa only [map_one] using eval_const 1 S
  have eval_add (x y : E) :
      eval (x + y) =ᶠ[(U : Filter (Finset E))] fun S ↦ eval x S + eval y S := by
    filter_upwards [hadj x, hadj y] with S hx hy
    rw [eval_eq S (add_mem hx hy), eval_eq S hx, eval_eq S hy]
    exact map_add (f S) ⟨x, hx⟩ ⟨y, hy⟩
  have eval_mul (x y : E) :
      eval (x * y) =ᶠ[(U : Filter (Finset E))] fun S ↦ eval x S * eval y S := by
    filter_upwards [hadj x, hadj y] with S hx hy
    rw [eval_eq S (mul_mem hx hy), eval_eq S hx, eval_eq S hy]
    exact map_mul (f S) ⟨x, hx⟩ ⟨y, hy⟩
  have eval_neg (x : E) :
      eval (-x) =ᶠ[(U : Filter (Finset E))] fun S ↦ -eval x S := by
    filter_upwards [hadj x] with S hx
    rw [eval_eq S (neg_mem hx), eval_eq S hx]
    exact map_neg (f S) ⟨x, hx⟩
  have eval_inv {x : E} (hx : x ≠ 0) :
      (fun S ↦ eval x S * eval x⁻¹ S) =ᶠ[(U : Filter (Finset E))] fun _ ↦ 1 := by
    filter_upwards [eval_mul x x⁻¹] with S hS
    exact hS.symm.trans ((congrArg (fun y ↦ eval y S) (mul_inv_cancel₀ hx)).trans (eval_one S))
  have hlimit (x : E) (hx : ∀ᶠ S in (U : Filter (Finset E)), ‖eval x S‖ ≤ 1) :
      ∃ a : k, Tendsto (eval x) (U : Filter (Finset E)) (𝓝 a) := by
    have hball : Metric.closedBall (0 : k) 1 ∈ U.map (eval x) := by
      rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
      filter_upwards [hx] with S hS
      change dist (eval x S) 0 ≤ 1
      rwa [dist_zero_right]
    obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : k) 1).ultrafilter_le_nhds' _ hball
    exact ⟨a, by simpa only [Ultrafilter.coe_map, Tendsto] using ha⟩
  let R : Subring E :=
    { carrier := {x | ∃ a : k, Tendsto (eval x) (U : Filter (Finset E)) (𝓝 a)}
      zero_mem' := ⟨0, tendsto_const_nhds.congr fun S ↦ (eval_zero S).symm⟩
      one_mem' := ⟨1, tendsto_const_nhds.congr fun S ↦ (eval_one S).symm⟩
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a + b, (ha.add hb).congr' (eval_add x y).symm⟩
      mul_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨a * b, (ha.mul hb).congr' (eval_mul x y).symm⟩
      neg_mem' := by
        rintro x ⟨a, ha⟩
        exact ⟨-a, ha.neg.congr' (eval_neg x).symm⟩ }
  let V : ValuationSubring E :=
    { toSubring := R
      mem_or_inv_mem' := by
        intro x
        by_cases hx : x = 0
        · exact Or.inl (hx.symm ▸ R.zero_mem)
        rcases U.em (fun S ↦ ‖eval x S‖ ≤ 1) with hb | hb
        · exact Or.inl (hlimit x hb)
        · refine Or.inr (hlimit x⁻¹ ?_)
          filter_upwards [hb, eval_inv hx] with S hn hprod
          have hnorm : ‖eval x S‖ * ‖eval x⁻¹ S‖ = 1 := by
            rw [← norm_mul, hprod, norm_one]
          calc
            ‖eval x⁻¹ S‖ = 1 * ‖eval x⁻¹ S‖ := (one_mul _).symm
            _ ≤ ‖eval x S‖ * ‖eval x⁻¹ S‖ :=
              mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hn)) (norm_nonneg _)
            _ = 1 := hnorm }
  have const_tendsto (a : k) : Tendsto (eval (algebraMap k E a)) (U : Filter (Finset E)) (𝓝 a) :=
    tendsto_const_nhds.congr fun S ↦ (eval_const a S).symm
  refine ⟨V, fun a ↦ ⟨a, const_tendsto a⟩, ?_⟩
  rintro x ⟨a, ha⟩
  let y := x - algebraMap k E a
  refine ⟨a, V.mem_nonunits_iff_or.mpr ?_⟩
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr ?_
  rintro ⟨b, hb⟩
  have hy₀ : Tendsto (eval y) (U : Filter (Finset E)) (𝓝 0) := by
    have he : eval y =ᶠ[(U : Filter (Finset E))] fun S ↦ eval x S - eval (algebraMap k E a) S := by
      rw [show y = x + -(algebraMap k E a) from sub_eq_add_neg ..]
      filter_upwards [eval_add x (-(algebraMap k E a)), eval_neg (algebraMap k E a)] with S h₁ h₂
      rw [h₁, h₂, sub_eq_add_neg]
    simpa only [sub_self] using (ha.sub (const_tendsto a)).congr' he.symm
  have hz : Tendsto (fun S ↦ eval y S * eval y⁻¹ S) (U : Filter (Finset E)) (𝓝 0) := by
    simpa only [zero_mul] using hy₀.mul hb
  exact zero_ne_one (tendsto_nhds_unique hz (tendsto_const_nhds.congr' (eval_inv hy).symm))

end SectionConjecture.Standard
