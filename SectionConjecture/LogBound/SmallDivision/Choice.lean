import SectionConjecture.LogBound.SmallDivision.Roots

/-!
# Fix the local field and then take the multiple

In §§11–12 first arrange one multiple on the chart. The additions
from that starting value require only a finite coefficient list.
After fixing the field we may impose further divisibility and
neighborhood conditions on the actual multiple, still controlling
all canonical dyadic divisions.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV AV.Local Vertical Vertical.Coefficients Coordinates Division SmallDivision
open scoped Classical

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}

namespace Original.Charts

variable (W : Patch T (PadicAlgCl p)) (z : ρ → l.T.R)

/-- Any sufficiently divisible multiple can be taken inside a specified
coordinate ball as well as a prescribed neighborhood in the full tuple. -/
private theorem enter (ha : m ≤ P.a) {r : ℝ} (hr : 0 < r)
    {N : ℕ} (hN : 0 < N) {H : Set l.Space} (hH : H ∈ 𝓝 l.zero) :
    ∃ s : l.Multiple, N ∣ s.M ∧ s.tuple ∈ H ∧
      Near W.ball.s (l.T.atZero (PadicAlgCl p)) s.q r := by
  have he : ∀ᶠ w : l.Space in 𝓝 l.zero, ∀ a ∈ W.ball.s,
      ‖w.1 a - l.T.atZero (PadicAlgCl p) a‖ ≤ r := by
    apply (eventually_all_finset _).mpr
    intro a _
    have ht := ((continuous_apply a).comp
      (continuous_fst : Continuous fun w : l.Space => w.1)).tendsto l.zero
    exact (tendsto_iff_norm_sub_tendsto_zero.mp ht).eventually (ge_mem_nhds hr)
  obtain ⟨s, hs, h, hn⟩ := l.choose ha hN (inter_mem hH he)
  exact ⟨s, hs, h, hn⟩

/-- The field precedes the final divisibility and smallness conditions.
All the shifted coordinates, including (12.5), lie in it at once. -/
theorem choose_over [Finite σ] [Finite ρ] (ha : m ≤ P.a) :
    ∀ᶠ S : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] S) ∧
      ∀ (N : ℕ), 0 < N → ∀ H ∈ 𝓝 l.zero,
        ∃ s : l.Multiple, N ∣ s.M ∧ s.tuple ∈ H ∧ Nonempty (LocalData W z S s) := by
  let B := W.ball
  obtain ⟨s₀, _, _, h₀⟩ := enter W ha B.pos (N := 1) zero_lt_one univ_mem
  let b₀ : B.Point := ⟨s₀.q, h₀⟩
  let a := ((Set.finite_range u).union (Set.finite_range z)).toFinset
  obtain ⟨r, h, hr⟩ := ((B.vertical ℚ_[p] l.sectionAtZero).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 B.r from Ioc_mem_nhdsGT B.pos)).exists
  filter_upwards [B.uniform_field B.padic x.odd (prime_small p) ℚ_[p] a,
    B.defined ℚ_[p] b₀, h] with S hS hd hv
  refine ⟨hS.1, fun N hN H hH => ?_⟩
  obtain ⟨s, hs, hH', hn⟩ := enter W ha hr.1 (Nat.mul_pos hN s₀.pos) hH
  let b : B.Point := ⟨s.q, hn.mono hr.2⟩
  have hb : Defined ℚ_[p] B.s S b.val := by
    obtain ⟨m, hm⟩ := dvd_trans (dvd_mul_left _ _) hs
    have he : b = B.mult m b₀ := by
      apply B.ext
      rw [B.point_mult]
      change l.T.toChart.point s.q = m • l.T.toChart.point s₀.q
      rw [s.eq, s₀.eq, hm, mul_comm, mul_smul]
    rw [he]
    exact hd _
  refine ⟨s, dvd_trans (dvd_mul_right _ _) hs, hH', ⟨⟨b, rfl, ?_⟩⟩⟩
  intro j i
  let q := B.root B.padic x.odd (prime_small p) j b
  have hq : 2 ^ j • l.T.toChart.point q.val = l.T.toChart.point s.q :=
    B.point_root B.padic x.odd (prime_small p) j b
  obtain ⟨v, hlog, hz⟩ := s.logTuple_divide (by positivity : 0 < (2 : ℕ) ^ j) z q.val hq
  obtain ⟨hq', hq'', hv'⟩ := hS.2 b hb j
  have hsmall := B.near_root B.padic x.odd (prime_small p) j b hr.1.le hr.2 hn
  have hbase : l.T.HasLog (l.T.toChart.point q.val) v := by
    simpa only [l.sectionAtZero.at_point] using hlog.base
  rcases i with i | i | i
  · exact hq'' (u i) ((Set.Finite.mem_toFinset _).mpr (.inl (Set.mem_range_self i)))
  · apply (field ℚ_[p] S).add_mem (one_mem _)
    change ((s.logTuple z).divide l.sectionAtZero (2 ^ j) q.val).z i ∈ _
    rw [hz]
    exact hv' v hbase (z i) ((Set.Finite.mem_toFinset _).mpr (.inr (Set.mem_range_self i)))
  · exact (field ℚ_[p] S).add_mem (one_mem _) (hv q hsmall hq' _ _ hlog i)

end Original.Charts
end
end SectionConjecture.LogBound.Counterexample
