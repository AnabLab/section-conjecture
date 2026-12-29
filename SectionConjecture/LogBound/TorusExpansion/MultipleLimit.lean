import SectionConjecture.LogBound.InverseChart.AtLevels

/-!
# All multiples above nearby centres

Trperiod 779–855. The disk estimate on integer multiples is uniform
in the multiplier. Apply it after the uniform estimate on roots to
obtain the neighbourhood needed for evaluating the logarithm.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}

namespace Level

variable {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}

/-- The affine point of an integer multiple of the level point. -/
def multiple (t : Level W z I) (m : ℕ) : l.T.R →ₐ[k] ℂ_[p] :=
  (completion k p).comp (W.ball.mult m (t.d.root t.n)).val

theorem point_multiple (t : Level W z I) (m : ℕ) :
    l.T.toChart.point (t.multiple m) = m • l.T.toChart.point t.point := by
  rw [multiple, point, ← Chart.map_point, ← Chart.map_point, W.ball.point_mult, map_nsmul]

theorem tendsto_mult (hu : ∀ i, u i ∈ W.ball.s) (i : σ) :
    Tendsto (fun t : Level W z I × ℕ => t.1.multiple t.2 (u i))
      (comap Prod.fst near) (𝓝 (algebraMap k ℂ_[p] (l.T.origin (u i)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := min (ε / 2) W.ball.r
  have hδ : 0 < δ := lt_min (half_pos hε) W.ball.pos
  have he : ∀ᶠ w : l.Space in 𝓝 l.zero, ∀ c ∈ W.ball.s,
      ‖w.1 c - l.T.atZero (PadicAlgCl p) c‖ ≤ δ := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    have hc := ((continuous_apply c).comp
      (continuous_fst : Continuous fun w : l.Space => w.1)).tendsto l.zero
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (ge_mem_nhds hδ)
  filter_upwards [(he.comap (fun t : Level W z I => t.s.tuple)).comap Prod.fst] with ⟨t, m⟩ ht
  have hq : Near W.ball.s (l.T.atZero (PadicAlgCl p)) t.d.center.val δ := by
    rw [t.d.actual]
    exact ht
  have hr := W.ball.near_root W.ball.padic x.odd (prime_small p) t.n t.d.center
    hδ.le (min_le_right ..) hq
  have hm := (W.ball.near_mult m (t.d.root t.n) hδ.le (min_le_right ..) hr).mono
    (mul_le_of_le_one_left hδ.le (IsUltrametricDist.norm_natCast_le_one _ _))
  rw [dist_eq_norm]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] ((W.ball.mult m (t.d.root t.n)).val (u i)) -
    algebraMap (PadicAlgCl p) ℂ_[p] (l.T.atZero (PadicAlgCl p) (u i))‖ < ε
  rw [← map_sub]
  refine (UniformSpace.Completion.norm_coe ((W.ball.mult m (t.d.root t.n)).val (u i) -
    l.T.atZero (PadicAlgCl p) (u i))).trans_lt ?_
  exact (hm _ (hu i)).trans_lt ((min_le_left ..).trans_lt (half_lt_self hε))

theorem multiples_near (hu : Algebra.adjoin k (Set.range u) = ⊤) (hs : ∀ i, u i ∈ W.ball.s)
    (a : l.T.R) (U : Set ℂ_[p]) (hU : U ∈ 𝓝 (algebraMap k ℂ_[p] (l.T.origin a))) :
    ∀ᶠ t : Level W z I in near, ∀ m, t.multiple m a ∈ U := by
  have h := tendsto_generators hu (y := fun t : Level W z I × ℕ => t.1.multiple t.2)
    (tendsto_mult hs) a
  filter_upwards [eventually_comap.mp (h.eventually hU)] with t ht m
  exact ht (t, m) rfl

end Level
end
end SectionConjecture.LogBound.InverseChart
