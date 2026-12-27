import SectionConjecture.AbelianVarieties.Tangent
import SectionConjecture.LogBound.InverseChart.Quadratic
import SectionConjecture.LogBound.InverseChart.Evaluation

/-!
# Reading the base logarithm in all requested directions

Trperiod 779–815. The base logarithm annihilates the square of
the origin ideal. Consequently it acts on the displayed functions
by the same cotangent matrix as in the formal entries.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV InverseChart MvPowerSeries

variable {k K σ J : Type} [Field k] [NormedField K] [Algebra k K]
  {G : AbVar k} {O : OriginChart G} {u : σ → O.R} {Y : G.Point K} {a : O.R → K}

theorem base_entry (b : Parameters O.origin u) (h : O.HasLog Y a) (z : O.R) :
    ∑ j, algebraMap k K (b.slope z j) * a (b.coord j) = a z := by
  have h₀ (r : O.R) (hr : r ∈ aug O.origin) : O.atZero K r = 0 := by
    change algebraMap k K (O.origin r) = 0
    rw [show O.origin r = 0 from hr, map_zero]
  have he : a (b.rest z) = 0 := by
    have hr := b.rest_mem z
    rw [sq] at hr
    refine Submodule.smul_induction_on hr ?_ ?_
    · intro x hx y hy
      rw [smul_eq_mul, h.mul, h₀ x hx, h₀ y hy, zero_mul, mul_zero, zero_add]
    · intro x y hx hy
      rw [h.add, hx, hy, zero_add]
  have ht := congrArg h.linear (b.decompose z)
  rw [map_add, map_add, map_sum] at ht
  simp only [map_smul] at ht
  simpa only [OriginChart.HasLog.linear_apply, h.on_scalars, he, add_zero,
    zero_add, Algebra.smul_def] using ht.symm

variable [IsUltrametricDist K]

theorem weighted_sum {p : J → K} {v : σ → K} {g : σ → MvPowerSeries J k}
    (h : ∀ i, Evaluates (algebraMap k K) p (g i) (v i))
    (w : σ → k) (s : Finset σ) : Evaluates (algebraMap k K) p (∑ i ∈ s, w i • g i)
      (∑ i ∈ s, algebraMap k K (w i) * v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [map_zero, Finset.sum_empty] using
      (Evaluates.const (ψ := algebraMap k K) (x := p) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, smul_eq_C_mul]
    exact ((Evaluates.const _).mul (h i)).add ih

end SectionConjecture.LogBound.LogComparison
