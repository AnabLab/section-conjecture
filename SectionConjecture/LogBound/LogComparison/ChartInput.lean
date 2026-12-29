import SectionConjecture.LogBound.LogComparison.Reads
import SectionConjecture.LogBound.InverseChart.Agreement
import SectionConjecture.LogBound.LocalSeries.ChartConvergence

/-!
# The unscaled inverse chart along a family

Trperiod 779–855. Remove the scale from the comparison on the
selected coordinates. Every regular coordinate then has its actual
value under the unscaled inverse.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open Filter Topology MvPowerSeries InverseChart LocalSeries

variable {k K R σ I : Type} [Field k] [NormedField K] [Algebra k K]
  [CommRing R] [Algebra k R] {q : R →ₐ[k] k} {u : σ → R} {b : Parameters q u}
  {f : R →ₐ[k] b.Series} {l : Filter I} {x : I → R →ₐ[k] K}

/-- Every regular function on the chart tends to its value at zero. -/
def Near (q : R →ₐ[k] k) (l : Filter I) (x : I → R →ₐ[k] K) : Prop :=
  ∀ a, Tendsto (fun t => x t a) l (𝓝 (algebraMap k K (q a)))

theorem Near.parameters (hx : Near q l x) (b : Parameters q u) :
    Tendsto (fun t => x t ∘ b.coord) l (𝓝 (0 : b.J → K)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [Function.comp_apply, b.coord_zero, map_zero, Pi.zero_apply] using hx (b.coord i)

variable [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

/-- The selected inverse and its affine coefficient bound at one scale. -/
structure ChartInput (f : R →ₐ[k] b.Series) (ψ : k →+* K) : Prop where
  generators : Algebra.adjoin k (Set.range u) = ⊤
  inverse : b.IsInverse f
  scaled : ∃ a : k, a ≠ 0 ∧ ∀ i d, d ≠ 0 → ‖ψ (coeff d (scale b.J a (f (u i))))‖ ≤ 1

omit [Algebra k K] [Fintype σ] [CompleteSpace K] in
theorem ChartInput.converges {ψ : k →+* K} (D : ChartInput f ψ) (a : R) :
    f a ∈ convergent ψ b.J := by
  obtain ⟨c, hc, hi⟩ := D.scaled
  exact chart D.generators hc hi a

theorem ChartInput.read (D : ChartInput f (algebraMap k K)) (hx : Near q l x) (a : R) :
    Reads (algebraMap k K) l (fun t => x t ∘ b.coord) (f a) (fun t => x t a) := by
  obtain ⟨c, hc, hi⟩ := D.scaled
  refine ⟨D.converges a, ?_⟩
  filter_upwards [D.inverse.agreement D.generators hc hi hx] with t ht
  exact (evaluate_scale hc).mp (ht a)

end SectionConjecture.LogBound.LogComparison
