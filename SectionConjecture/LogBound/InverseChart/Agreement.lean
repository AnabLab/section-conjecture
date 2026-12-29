import SectionConjecture.LogBound.InverseChart.PointLimit
import SectionConjecture.LogBound.InverseChart.ScaledSystem
import SectionConjecture.LogBound.InverseChart.UniqueGerm

/-!
# Agreement with nearby points

Trperiod 779–795. Use the selected parameters of an actual point,
divided by the scale, as inputs to the convergent inverse. The result
is a point with the same parameters in the same germ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart.Parameters

noncomputable section

open Filter Topology MvPowerSeries

variable {k R σ ι K : Type} [Field k] [CommRing R] [Algebra k R]
  [NormedField K] [Algebra k K] {q : R →ₐ[k] k} {u : σ → R} {l : Filter ι}
  (b : Parameters q u) {x : ι → R →ₐ[k] K} {a : k}

/-- Parameter differences at the point, in the scaled variables. -/
def input (a : k) (x : R →ₐ[k] K) (i : b.J) : K :=
  x (b.coord i) / algebraMap k K a

theorem tendsto_input (a : k)
    (hx : ∀ r, Tendsto (fun t => x t r) l (𝓝 (algebraMap k K (q r)))) :
    Tendsto (fun t => b.input a (x t)) l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [input, coord_zero, map_zero, zero_div, Pi.zero_apply] using
    (hx (b.coord i)).div_const (algebraMap k K a)

variable [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]
  {b} {f : R →ₐ[k] b.Series}

theorem IsInverse.agreement (hf : b.IsInverse f)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (ha : a ≠ 0)
    (hi : ∀ i d, d ≠ 0 → ‖algebraMap k K (coeff d (scale b.J a (f (u i))))‖ ≤ 1)
    (hx : ∀ r, Tendsto (fun t => x t r) l (𝓝 (algebraMap k K (q r)))) :
    ∀ᶠ t in l, ∀ r, Evaluates (algebraMap k K) (b.input a (x t))
      (scale b.J a (f r)) (x t r) := by
  let g := (scale b.J a).comp f
  have h₀ (r : R) : constantCoeff (g r) = q r := (scale_constant a (f r)).trans (hf.origin r)
  obtain ⟨y, hy, he⟩ := point_limit hu h₀ hi (b.tendsto_input a hx)
  have h : ∀ᶠ t in l, ∀ i, x t (b.coord i) = y t (b.coord i) := by
    filter_upwards [he] with t ht i
    have hi := ht (b.coord i)
    have heq : g (b.coord i) = C a * X i := by
      rw [show g (b.coord i) = scale b.J a (f (b.coord i)) from rfl, coord, hf.parameter,
        scale_X, smul_eq_C_mul]
    rw [heq] at hi
    rw [hi.unique ((Evaluates.const a).mul (Evaluates.variable_eval i)), input,
      mul_div_cancel₀ _ ((map_ne_zero_iff _ (algebraMap k K).injective).mpr ha)]
  filter_upwards [he, b.eventually_eq hu hx hy h] with t ht hxy
  rw [← hxy] at ht
  exact ht

end
end SectionConjecture.LogBound.InverseChart.Parameters
