import SectionConjecture.LogBound.InverseChart.Quadratic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Separation of actual points near the origin

Trperiod 779–815. Along two families tending to the origin, a
regular function has difference bounded by the coordinate distance.
In the square of the augmentation ideal the difference is little-o
of that distance. Agreement of the parameters thus forces eventual
agreement on the whole chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Filter Topology Asymptotics

variable {k R σ K ι : Type} [Field k] [CommRing R] [Algebra k R] [NormedField K]
  [Algebra k K] [Fintype σ] {q : R →ₐ[k] k} {u : σ → R}
  {l : Filter ι} {x y : ι → R →ₐ[k] K}

/-- Coordinate differences between two indexed families. -/
def delta (u : σ → R) (x y : ι → R →ₐ[k] K) (t : ι) (i : σ) : K :=
  x t (u i) - y t (u i)

variable (hu : Algebra.adjoin k (Set.range u) = ⊤)
  (hx : ∀ a, Tendsto (fun t => x t a) l (𝓝 (algebraMap k K (q a))))
  (hy : ∀ a, Tendsto (fun t => y t a) l (𝓝 (algebraMap k K (q a))))

include hu hx hy

private theorem regular_diff (a : R) :
    (fun t => x t a - y t a) =O[l] fun t => ‖delta u x y t‖ := by
  have ha : a ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
  induction ha using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    refine IsBigO.of_bound' (Eventually.of_forall fun t => ?_)
    rw [norm_norm]
    exact norm_le_pi_norm (delta u x y t) i
  | algebraMap r =>
    exact IsBigO.of_bound' (Eventually.of_forall fun t => by simp)
  | add a b _ _ ha hb =>
    simpa only [map_add, add_sub_add_comm] using ha.add hb
  | mul a b _ _ ha hb =>
    have h₁ := ha.mul (isBigO_const_of_tendsto (hx b) (one_ne_zero (α := ℝ)))
    have h₂ := (isBigO_const_of_tendsto (hy a) (one_ne_zero (α := ℝ))).mul hb
    simp only [mul_one] at h₁
    simp only [one_mul] at h₂
    refine (h₁.add h₂).congr_left fun t => ?_
    simp only [map_mul]; ring

private theorem square_diff {a : R} (ha : a ∈ aug q ^ 2) :
    (fun t => x t a - y t a) =o[l] fun t => ‖delta u x y t‖ := by
  rw [sq] at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro a ha c hc
    have hx₀ : Tendsto (fun t => x t c) l (𝓝 0) := by
      simpa only [show q c = 0 from hc, map_zero] using hx c
    have hy₀ : Tendsto (fun t => y t a) l (𝓝 0) := by
      simpa only [show q a = 0 from ha, map_zero] using hy a
    have h₁ := (regular_diff hu hx hy a).mul_isLittleO ((isLittleO_one_iff ℝ).mpr hx₀)
    have h₂ := ((isLittleO_one_iff ℝ).mpr hy₀).mul_isBigO (regular_diff hu hx hy c)
    simp only [mul_one] at h₁
    simp only [one_mul] at h₂
    refine (h₁.add h₂).congr_left fun t => ?_
    simp only [smul_eq_mul, map_mul]; ring
  · intro a c ha hc
    simpa only [map_add, add_sub_add_comm] using ha.add hc

theorem Parameters.eventually_eq (b : Parameters q u)
    (h : ∀ᶠ t in l, ∀ i, x t (b.coord i) = y t (b.coord i)) :
    ∀ᶠ t in l, x t = y t := by
  have he : delta u x y =o[l] fun t => ‖delta u x y t‖ := by
    refine isLittleO_pi.mpr fun i => ?_
    refine (square_diff hu hx hy (b.rest_mem (u i))).congr' ?_ EventuallyEq.rfl
    filter_upwards [h] with t ht
    simp only [delta, rest, map_sub, AlgHom.commutes, map_sum, map_smul, ht]
    abel
  filter_upwards [he.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  rw [norm_norm] at ht
  have heq : delta u x y t = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (delta u x y t)])
  apply AlgHom.ext_of_adjoin_eq_top hu
  rintro _ ⟨i, rfl⟩
  exact sub_eq_zero.mp (congrFun heq i)

end
end SectionConjecture.LogBound.InverseChart
