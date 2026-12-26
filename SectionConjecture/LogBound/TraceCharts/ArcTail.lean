import SectionConjecture.LogBound.LocalSplitting.ReceiverInputs
import SectionConjecture.LogBound.TraceCharts.GraphGate

/-!
# A uniform complex radius for the corrected time polynomial

Trperiod 981–1013 and trmean 316–323. The time series with the origin
removed starts in positive degree. A geometric bound in the powered
variables gives any fixed chart depth along the whole displacement,
independently of the truncation, winding and targets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Radial Ground LocalSplitting Specialize
open Real (exp log)
open scoped Classical

variable {J : Type} [Fintype J]

/-- Sum only the positive degrees of the time polynomial. The ratio
includes the archimedean growth rate of its coefficients. -/
theorem corrected_norm_arch (τ : qbar →+* ℂ) (z : J → ℂ)
    (e : J → ℕ+) (t r : J) (n : ℕ) (a : ℕ → qbar) (ha : a 0 = 0)
    {C ρ : ℝ} (hc : ∀ m, 0 < m → ‖τ (a m)‖ ≤ exp (C * m))
    (ht : exp C * ‖z t‖ ^ (e t : ℕ) ≤ ρ) (hρ : ρ < 1) :
    Absolute τ z (Axes.corrected e t r n a) ∧
      termNorm τ z (Axes.corrected e t r n a) ≤ ρ / (1 - ρ) + ‖z r‖ ^ (e r : ℕ) := by
  let f (m : ℕ) := sew J qbar (MvPowerSeries.C (a m) *
    (MvPowerSeries.X t ^ (e t : ℕ)) ^ m)
  have hf (m : ℕ) : Absolute τ z (f m) := by
    unfold f
    rw [arc_term, sew_monomial]
    exact absolute_single _ (fun j _ => Sew.extend_nonneg _ j)
  have h₀ : f 0 = 0 := by simp [f, ha]
  have hpos : 0 ≤ ρ := le_trans (by positivity) ht
  have hn (m : ℕ) : termNorm τ z (f (m + 1)) ≤ ρ * ρ ^ m := by
    unfold f
    rw [arc_term, sew_monomial, termNorm_single, Sew.mon_extend_single, norm_pow, pow_mul,
      ← pow_succ']
    refine (mul_le_mul_of_nonneg_right (hc (m + 1) (Nat.succ_pos m))
      (by positivity)).trans ?_
    rw [mul_comm C, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ht _
  rw [Axes.corrected, map_add, map_sum]
  change Absolute τ z ((∑ m ∈ Finset.range (n + 1), f m) + Axes.power e r) ∧
    termNorm τ z ((∑ m ∈ Finset.range (n + 1), f m) + Axes.power e r) ≤ _
  rw [Finset.sum_range_succ', h₀, add_zero]
  have hs := absolute_sum (Finset.range n) (fun m => f (m + 1)) (fun i _ => hf (i + 1))
  obtain ⟨hr, he⟩ := power_norm τ z e r
  refine ⟨hs.add hr, (termNorm_add_le hs hr).trans (add_le_add ?_ he.le)⟩
  refine (termNorm_sum_le _ _ (fun i => hf (i + 1))).trans
    ((Finset.sum_le_sum fun i _ => hn i).trans ?_)
  rw [← Finset.mul_sum, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hpos
  have h := hasSum_geometric_of_lt_one hpos hρ
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ fun _ _ => by positivity

variable {F V D : Type} [Field F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)
  [Fintype D] {a : ℕ} {H L : ℝ}
  (w : V → ℕ) (c : ℕ) (P : Chart φ V D a H L) (y : D → Small φ v U.t b)

/-- The same coefficient bound works for every complex embedding
and every choice of targets. -/
theorem increment_arch (hL : 0 ≤ L) (τ : qbar →+* ℂ) (i : V) (m : ℕ) (hm : 0 < m) :
    ‖τ (U.increment w c P y i m)‖ ≤ exp (archRate p c (U.rate D L) * m) := by
  let o := Emb.ofCompleted none τ
  have ho : o.base = none := rfl
  rw [Rule.increment_eq]
  have hg := grouped_bound _ (φ ∘ U.d) (U.digits ∘ y) (by positivity : 0 ≤ L + 1)
    U.nonneg (lifted_bound φ (w i) (P.growth i)) U.bound m o m hm le_rfl
  simp only [Emb.arch, ho, ite_true] at hg
  have hb := coeff_arch p c _ ho hg
  rw [← Emb.norm_cHom, Emb.cHom_ofCompleted] at hb
  exact hb

/-- A sufficient depth of the ordinary time, errors and perturbations.
It depends on the time rate and the requested chart depth alone. -/
noncomputable def arcDepth (C R : ℝ) : ℝ := C + max R 0 + log 4

private theorem arcDepth_le {C R : ℝ} (hC : 0 ≤ C) :
    ∃ ρ < (1 : ℝ), exp C * exp (-arcDepth C R) ≤ ρ ∧
      ρ / (1 - ρ) + exp (-arcDepth C R) ≤ exp (-R) ∧ exp (-arcDepth C R) ≤ exp (-R) := by
  let ρ := exp (-max R 0) / 4
  have hpos : 0 < ρ := by unfold ρ; positivity
  have h₁ : ρ ≤ 1 / 4 :=
    div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
      (by norm_num)
  have h₂ : ρ ≤ exp (-R) / 4 :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
      (by norm_num)
  have he : exp C * exp (-arcDepth C R) = ρ := by
    rw [← Real.exp_add, arcDepth, show C + -(C + max R 0 + log 4) = -max R 0 - log 4 by ring,
      Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
  have h₃ : exp (-arcDepth C R) ≤ ρ :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hC)).trans_eq he
  have h₄ : ρ / (1 - ρ) ≤ 2 * ρ := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith
  exact ⟨ρ, by linarith, he.le, by linarith, by linarith⟩

variable {A X I : Type} [Fintype A] {d : Axes J} (E : IntermediateField ℚ qbar)
  (hE : ∀ x, φ x ∈ E) (eA : A → ℕ+) (e : J → ℕ+) (t : A) (r : X → A)
  (n : ℕ) (slot : X → V) (δ : I → J) (hd : ∀ i, δ i ∈ d.free)

/-- A depth test at infinity in the powered coordinates of the
physical substitution, uniform in the selected truncation. -/
theorem arc_within_arch (hL : 0 ≤ L) (τ : qbar →+* ℂ) (R : ℝ) (z : A ⊕ J → ℂ)
    (ht : ‖z (.inl t)‖ ^ (eA t : ℕ) ≤ exp (-arcDepth (archRate p c (U.rate D L)) R))
    (hr : ∀ i, ‖z (.inl (r i))‖ ^ (eA (r i) : ℕ) ≤
      exp (-arcDepth (archRate p c (U.rate D L)) R))
    (hδ : ∀ i, ‖z (.inr (δ i))‖ ^ (e (δ i) : ℕ) ≤
      exp (-arcDepth (archRate p c (U.rate D L)) R)) :
    Within (Emb.ofCompleted none τ) z (Axes.arc U w c P y E eA e t r n slot δ hE hd) R := by
  have hC : 0 ≤ archRate p c (U.rate D L) := by
    have := U.rate_nonneg D hL
    unfold archRate
    positivity
  obtain ⟨ρ, hρ, ht', hr', hδ'⟩ := arcDepth_le (R := R) hC
  unfold Within
  rw [Emb.cHom_ofCompleted]
  rintro (i | i)
  · obtain ⟨ha, hn⟩ := corrected_norm_arch τ z (Sum.elim eA e) (.inl t) (.inl (r i)) n _
      (U.increment_zero w c P y (slot i)) (increment_arch U w c P y hL τ (slot i))
      ((mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ht') hρ
    exact ⟨ha, hn.trans ((add_le_add le_rfl (hr i)).trans hr')⟩
  · obtain ⟨ha, hn⟩ := power_norm τ z (Sum.elim eA e) (.inr (δ i))
    exact ⟨ha, hn.le.trans ((hδ i).trans hδ')⟩

/-- On the angular path only free roots are scaled. In each powered
coordinate this gives a factor of norm at most one for every winding.
The two retained coordinates can take arbitrary fixed values. -/
theorem arc_within_tint (hL : 0 ≤ L) (τ : qbar →+* ℂ) (R : ℝ)
    (S : A ⊕ J → ℝ) (θ : A ⊕ J → Circle)
    (ht : arcDepth (archRate p c (U.rate D L)) R ≤ S (.inl t))
    (hr : ∀ i, arcDepth (archRate p c (U.rate D L)) R ≤ S (.inl (r i)))
    (hδ : ∀ i, arcDepth (archRate p c (U.rate D L)) R ≤ S (.inr (δ i)))
    (σ κ : ℂ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Within (Emb.ofCompleted none τ)
      (holdSample (d.right A) σ κ (s • tint (Sum.elim eA e) S θ))
      (Axes.arc U w c P y E eA e t r n slot δ hE hd) R := by
  let K := arcDepth (archRate p c (U.rate D L)) R
  let f := Sum.elim eA e
  have h (j : A ⊕ J) (hj : j ∈ (d.right A).free) (hk : K ≤ S j) :
      ‖holdSample (d.right A) σ κ (s • tint f S θ) j‖ ^ (f j : ℕ) ≤ exp (-K) := by
    rw [holdSample_free _ _ _ _ _ hj, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    refine (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (norm_nonneg _) hs)).trans ?_
    rw [norm_tint, rad, ← Real.exp_nat_mul, mul_neg,
      mul_div_cancel₀ _ (by exact_mod_cast (f j).pos.ne')]
    exact Real.exp_le_exp.mpr (neg_le_neg hk)
  exact arc_within_arch U w c P y E hE eA e t r n slot δ hd hL τ R _
    (h _ (d.inl_free t) ht) (fun i => h _ (d.inl_free (r i)) (hr i))
    (fun i => h _ (d.inr_free _ (hd i)) (hδ i))

end SectionConjecture.LogBound.TraceCharts
