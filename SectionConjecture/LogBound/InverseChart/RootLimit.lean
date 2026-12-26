import SectionConjecture.LogBound.TorusSamples.ScaledParameters

/-!
# Uniform approach to the origin on the division tower

Trperiod 824–855. Pull the neighbourhood filter of the original tuple
back along all choices of centre and level. The root estimate is
uniform in this filter.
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

/-- A genuine local division together with its original tuple. -/
structure Level (W : Patch T (PadicAlgCl p)) (z : ρ → l.T.R) (I : Finset (PadicAlgCl p)) where
  s : l.Multiple
  d : LocalData W z I s
  n : ℕ

namespace Level

variable {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}

/-- Proximity is tested before taking any of the roots. -/
def near : Filter (Level W z I) := comap (fun t => t.s.tuple) (𝓝 l.zero)

/-- The actual level point after completion. -/
def point (t : Level W z I) : l.T.R →ₐ[k] ℂ_[p] :=
  (completion k p).comp (t.d.root t.n).val

theorem tendsto (hu : ∀ i, u i ∈ W.ball.s) (i : σ) :
    Tendsto (fun t : Level W z I => t.point (u i)) near (𝓝 (algebraMap k ℂ_[p] (l.T.origin (u i)))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := min (ε / 2) W.ball.r
  have hδ : 0 < δ := lt_min (half_pos hε) W.ball.pos
  have he : ∀ᶠ w : l.Space in 𝓝 l.zero, ∀ c ∈ W.ball.s,
      ‖w.1 c - l.T.atZero (PadicAlgCl p) c‖ ≤ δ := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    have hc := ((continuous_apply c).comp
      (continuous_fst : Continuous fun w : l.Space => w.1)).tendsto l.zero
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (ge_mem_nhds hδ)
  filter_upwards [he.comap (fun t : Level W z I => t.s.tuple)] with t ht
  have hq : Near W.ball.s (l.T.atZero (PadicAlgCl p)) t.d.center.val δ := by
    rw [t.d.actual]
    exact ht
  have hr := W.ball.near_root W.ball.padic x.odd (prime_small p) t.n t.d.center
    hδ.le (min_le_right ..) hq
  rw [dist_eq_norm]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] ((t.d.root t.n).val (u i)) -
    algebraMap (PadicAlgCl p) ℂ_[p] (l.T.atZero (PadicAlgCl p) (u i))‖ < ε
  rw [← map_sub]
  refine (UniformSpace.Completion.norm_coe ((t.d.root t.n).val (u i) -
    l.T.atZero (PadicAlgCl p) (u i))).trans_lt ?_
  exact (hr _ (hu i)).trans_lt ((min_le_left ..).trans_lt (half_lt_self hε))

end Level
end
end SectionConjecture.LogBound.InverseChart
