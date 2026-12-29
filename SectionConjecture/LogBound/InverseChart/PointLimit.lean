import SectionConjecture.LogBound.InverseChart.EvaluatePoint
import SectionConjecture.LogBound.InverseChart.SmallValue

/-!
# A convergent family of chart points

Trperiod 779–855. Evaluate the formal chart along parameters
tending to zero. The coefficient estimates on the generators give
convergence to the origin on the whole coordinate ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Filter Topology MvPowerSeries

variable {k R σ ι K : Type} [Field k] [CommRing R] [Algebra k R]
  [NormedField K] [Algebra k K] {q : R →ₐ[k] k} {u : σ → R} {l : Filter ι}

theorem tendsto_generators (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {y : ι → R →ₐ[k] K} (hy : ∀ i, Tendsto (fun t => y t (u i)) l
      (𝓝 (algebraMap k K (q (u i))))) (a : R) :
    Tendsto (fun t => y t a) l (𝓝 (algebraMap k K (q a))) := by
  have ha : a ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
  induction ha using Algebra.adjoin_induction with
  | mem r hr => obtain ⟨i, rfl⟩ := hr; exact hy i
  | algebraMap r => simpa using (tendsto_const_nhds (x := algebraMap k K r) (f := l))
  | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
  | mul a b _ _ ha hb => simpa only [map_mul] using ha.mul hb

variable {J : Type} [Fintype J] [IsUltrametricDist K] [CompleteSpace K]

theorem point_limit (hu : Algebra.adjoin k (Set.range u) = ⊤)
    {f : R →ₐ[k] MvPowerSeries J k} (hf : ∀ a, constantCoeff (f a) = q a)
    (hi : ∀ i d, d ≠ 0 → ‖algebraMap k K (coeff d (f (u i)))‖ ≤ 1)
    {x : ι → J → K} (hx : Tendsto x l (𝓝 0)) :
    ∃ y : ι → R →ₐ[k] K, (∀ a, Tendsto (fun t => y t a) l (𝓝 (algebraMap k K (q a)))) ∧
      ∀ᶠ t in l, ∀ a, Evaluates (algebraMap k K) (x t) (f a) (y t a) := by
  have h (t : ι) (ht : ‖x t‖ < 1) : ∃ y : R →ₐ[k] K,
      ∀ a, Evaluates (algebraMap k K) (x t) (f a) (y a) := by
    refine evaluate_point hu fun i => ?_
    obtain ⟨a, ha, _⟩ := small_value ht (hi i)
    exact ⟨a, ha⟩
  have : Nonempty (R →ₐ[k] K) := ⟨(Algebra.ofId k K).comp q⟩
  choose! y hy using h
  have he : ∀ᶠ t in l, ‖x t‖ < 1 := hx.norm.eventually (gt_mem_nhds (by simp))
  refine ⟨y, tendsto_generators hu ?_, he.mono hy⟩
  intro i
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by
    simpa only [norm_zero] using hx.norm)
  filter_upwards [he] with t ht
  obtain ⟨a, ha, hle⟩ := small_value ht (hi i)
  rwa [ha.unique (hy t ht (u i)), hf] at hle

end
end SectionConjecture.LogBound.InverseChart
