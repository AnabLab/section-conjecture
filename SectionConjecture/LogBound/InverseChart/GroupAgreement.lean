import SectionConjecture.LogBound.InverseChart.Agreement
import SectionConjecture.LogBound.InverseChart.GroupFunctions

/-!
# Evaluating the scaled group and torus series

Trperiod 779–815. At a nearby point the denominator equations
identify the torus values uniquely. Only the affine coordinates
enter the local uniqueness argument.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Filter Topology MvPowerSeries SAV AV TorusCharts

variable {k K σ τ ι : Type} [Field k] [NormedField K] [Algebra k K]
  {G : AbVar k} {O : OriginChart G} {u : σ → O.R} {V : Values O τ} (P : V.Presentation u)

theorem den_regular (x : O.R →ₐ[k] K) (hx : IsUnit (x V.den)) (i : σ ⊕ τ) :
    x (groupFunctions P i).den ≠ 0 := by
  cases i with
  | inl j => simp [groupFunctions]
  | inr j =>
    simp only [groupFunctions, Sum.elim_inr, MvPolynomial.comp_aeval_apply]
    exact (P.defined x hx j).ne_zero

variable [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]
  {b : Parameters O.origin u} {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)
  {a : k} {l : Filter ι} {x : ι → O.R →ₐ[k] K}

include P in
theorem group_agreement (hu : Algebra.adjoin k (Set.range u) = ⊤) (ha : a ≠ 0)
    (hi : ∀ i d, d ≠ 0 → ‖algebraMap k K (coeff d
      (groupValues u V ((scale b.J a).comp f) (regular_scale hf V _) i))‖ ≤ 1)
    (hx : ∀ i, Tendsto (fun t => x t (u i)) l (𝓝 (algebraMap k K (O.origin (u i))))) :
    ∀ᶠ t in l, ∀ h : IsUnit (x t V.den), ∀ i, Evaluates (algebraMap k K)
      (b.input a (x t)) (groupValues u V ((scale b.J a).comp f) (regular_scale hf V _) i)
      (groupValues u V (x t) h i) := by
  let g := (scale b.J a).comp f
  have h₀ := tendsto_generators hu hx
  have he := hf.agreement hu ha (fun i => hi (.inl i)) h₀
  have hs : ∀ᶠ t in l, ‖b.input a (x t)‖ < 1 :=
    (b.tendsto_input a h₀).norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [he, hs] with t ht hs h i
  obtain ⟨y, hy, _⟩ := small_value hs (hi i)
  have hn := (ht (groupFunctions P i).den).mul hy
  change Evaluates _ _ (g _ * _) _ at hn
  rw [group_relation P g (regular_scale hf V _) i] at hn
  have heq := hn.unique (ht (groupFunctions P i).num)
  rw [← group_relation P (x t) h i] at heq
  rwa [← mul_left_cancel₀ (den_regular P (x t) h i) heq]

end
end SectionConjecture.LogBound.InverseChart
