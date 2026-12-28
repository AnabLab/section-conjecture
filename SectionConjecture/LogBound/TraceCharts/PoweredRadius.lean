import SectionConjecture.LogBound.TraceCharts.ArcTail

/-!
# An open disk containing the displacement

Trperiod 981–1013. With strict depth inequalities, one open disk
about zero contains the whole displacement to the phase point.
The disk may shrink with the root orders. Its radius is chosen
before the angles and the two private samples.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize Filter Topology Metric
open Real (exp)
open scoped Classical

variable {J : Type} [Fintype J]

/-- The root orders enter the choice of radius. At the endpoint
the powered norm is independent of the root order. -/
theorem powered_radius (d : Axes J) (e : J → ℕ+) (S : J → ℝ) (K : ℝ) :
    ∃ r > 1, ∀ θ : J → Circle, ∀ σ κ : ℂ, ∀ z ∈ ball (0 : ℂ) r,
      ∀ j ∈ d.free, K < S j →
        ‖holdSample d σ κ (z • tint e S θ) j‖ ^ (e j : ℕ) ≤ exp (-K) := by
  have h : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ j, K < S j → r ^ (e j : ℕ) * exp (-S j) < exp (-K) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : K < S j
    · have hc : Continuous (fun r : ℝ => r ^ (e j : ℕ) * exp (-S j)) := by fun_prop
      have h₀ : 1 ^ (e j : ℕ) * exp (-S j) < exp (-K) := by
        simp only [one_pow, one_mul, Real.exp_lt_exp, neg_lt_neg_iff, hj]
      exact (hc.continuousAt.eventually (gt_mem_nhds h₀)).mono fun _ hr _ => hr
    exact Eventually.of_forall fun _ h => (hj h).elim
  have hi : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hk⟩ := (hi.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r, hr, fun θ σ κ z hz j hj hs => ?_⟩
  rw [holdSample_free _ _ _ _ _ hj, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    norm_tint, rad, ← Real.exp_nat_mul, mul_neg,
    mul_div_cancel₀ _ (by exact_mod_cast (e j).pos.ne')]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (mem_ball_zero_iff.mp hz).le _) (Real.exp_pos _).le).trans (hk j hs).le

/-- The common chart has only the independent powered arguments. -/
theorem common_within_disk {I : Type} {d : Axes J} (E : IntermediateField ℚ qbar)
    (e : J → ℕ+) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)
    (R : ℝ) (S : J → ℝ) (hδ : ∀ i, R < S (δ i)) :
    ∃ r > 1, ∀ τ : qbar →+* ℂ, ∀ θ : J → Circle, ∀ σ κ : ℂ, ∀ z ∈ ball (0 : ℂ) r,
      Within (Emb.ofCompleted none τ) (holdSample d σ κ (z • tint e S θ))
        (Axes.common E e δ hd) R := by
  obtain ⟨r, hr, hk⟩ := powered_radius d e S R
  exact ⟨r, hr, fun _ θ σ κ z hz => common_within E e δ hd
    (fun i => hk θ σ κ z hz _ (hd i) (hδ i))⟩

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)

variable {A X I : Type} [Fintype A] {d : Axes J} (E : IntermediateField ℚ qbar)
  (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : X → A)
  (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)

/-- Along the arc, one radius works for every choice of angles. -/
theorem arc_within_disk (hL : 0 ≤ L) (R : ℝ) (S : A ⊕ J → ℝ)
    (ht : arcDepth (archRate p c (U.rate D L)) R < S (.inl t))
    (hr : ∀ i, arcDepth (archRate p c (U.rate D L)) R < S (.inl (r i)))
    (hδ : ∀ i, arcDepth (archRate p c (U.rate D L)) R < S (.inr (δ i))) :
    ∃ ρ > 1, ∀ τ : qbar →+* ℂ, ∀ θ : A ⊕ J → Circle, ∀ σ κ : ℂ, ∀ z ∈ ball (0 : ℂ) ρ,
      Within (Emb.ofCompleted none τ)
        (holdSample (d.right A) σ κ (z • tint (Sum.elim eA e) S θ))
        (Axes.arc U w c P y E eA e t r n slot δ hE hd) R := by
  obtain ⟨ρ, hρ, hk⟩ := powered_radius (d.right A) (Sum.elim eA e) S
    (arcDepth (archRate p c (U.rate D L)) R)
  refine ⟨ρ, hρ, fun τ θ σ κ z hz => ?_⟩
  have h := hk θ σ κ z hz
  exact arc_within_arch U w c P y E hE eA e t r n slot δ hd hL τ R _
    (h _ (d.inl_free t) ht) (fun i => h _ (d.inl_free (r i)) (hr i))
    (fun i => h _ (d.inr_free _ (hd i)) (hδ i))

end SectionConjecture.LogBound.TraceCharts
