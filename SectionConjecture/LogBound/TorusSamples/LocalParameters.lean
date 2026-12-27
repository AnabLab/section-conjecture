import SectionConjecture.LogBound.TorusSamples.FixedField
import SectionConjecture.LogBound.SmallDivision.Choice

/-!
# A common digit disk for all genuine divisions

Trperiod 824–855. Any fixed list of displayed group coordinates
can be used for the local parameters. Subtract their values at
zero, and divide by the fixed integer scale. One neighbourhood
of the tuple suffices at every division level.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} [Finite σ] {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  (W : Patch T (PadicAlgCl p)) (z : ρ → l.T.R) {K : IntermediateField ℚ k}

omit [CharZero k] in
theorem eventually_origin (u : σ → l.T.R) :
    ∀ᶠ J : Finset (PadicAlgCl p) in atTop,
      ∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] J :=
  eventually_all.mpr fun i => eventually_mem ℚ_[p] (l.T.atZero (PadicAlgCl p) (u i))

omit [Finite σ] in
/-- The size condition uses the ordinary local norm. Each word is
chosen on the same alphabet, with no reference to a translation. -/
theorem local_parameters (hu : ∀ i, u i ∈ W.ball.s) {J : Finset (PadicAlgCl p)}
    (hJ : ∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] J)
    (D : FixedField K J) {b : ℕ} (A : Ground.Rule D.φ (localPlace D.ξ) ⟨p, Fact.out⟩ b)
    {a : ℕ} (ha : 0 < a) :
    ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z J s, ∀ r,
      ∃ Y : σ → Ground.Small D.φ (localPlace D.ξ) A.t b, ∀ i,
        (Y i).val.val = algebraMap (PadicAlgCl p) ℂ_[p]
          (((d.root r).val (u i) - l.T.atZero (PadicAlgCl p) (u i)) / a) := by
  let t := (localPlace D.ξ).abv (D.φ A.t) ^ b * ‖(a : PadicAlgCl p)‖
  have hn : 0 < ‖(a : PadicAlgCl p)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ha.ne')
  have ht : 0 < t := mul_pos (pow_pos ((localPlace D.ξ).abv.pos
    ((map_ne_zero_iff _ D.φ.injective).mpr A.ne)) b) hn
  let ε := min (t / 2) W.ball.r
  have hε : 0 < ε := lt_min (half_pos ht) W.ball.pos
  have he : ∀ᶠ w : l.Space in 𝓝 l.zero, ∀ c ∈ W.ball.s,
      ‖w.1 c - l.T.atZero (PadicAlgCl p) c‖ ≤ ε := by
    refine (eventually_all_finset _).mpr fun c _ => ?_
    have hc := ((continuous_apply c).comp
      (continuous_fst : Continuous fun w : l.Space => w.1)).tendsto l.zero
    exact (tendsto_iff_norm_sub_tendsto_zero.mp hc).eventually (ge_mem_nhds hε)
  refine ⟨_, he, fun s hs d r => ?_⟩
  have hq : Near W.ball.s (l.T.atZero (PadicAlgCl p)) d.center.val ε := by
    rw [d.actual]
    exact hs
  have hr := W.ball.near_root W.ball.padic x.odd (prime_small p) r d.center
    hε.le (min_le_right ..) hq
  have hs' (i : σ) : ∃ y : Ground.Small D.φ (localPlace D.ξ) A.t b,
      y.val.val = algebraMap (PadicAlgCl p) ℂ_[p]
        (((d.root r).val (u i) - l.T.atZero (PadicAlgCl p) (u i)) / a) := by
    have hd : (d.root r).val (u i) ∈ field ℚ_[p] J := d.defined r (.inl i)
    refine D.small A (sub_mem hd (hJ i)) a ?_
    rw [norm_div, div_lt_iff₀ hn]
    exact (hr _ (hu i)).trans_lt ((min_le_left ..).trans_lt (half_lt_self ht))
  choose Y hY using hs'
  exact ⟨Y, hY⟩

end
end SectionConjecture.LogBound.TorusSamples
