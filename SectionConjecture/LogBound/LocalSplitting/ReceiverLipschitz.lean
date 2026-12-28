import SectionConjecture.LogBound.LocalSplitting.GeneratorBound
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds
import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.ArcGates.PrincipalArch
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Analytic
import Mathlib.Analysis.Complex.Schwarz

/-!
# A uniform Lipschitz bound for the ordinary Taylor inverse

The radius is in the unrooted arguments. The control may be the additional
one supplied by `Lift.generator_bound` for the requested finite list.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open MovingGates Specialize ArcGates Metric
open Real (exp)
open scoped Classical

variable {Z : Type} [Fintype Z]

/-- Apply Schwarz on an entire ball in argument space. This works for
the empty list of variables as well. -/
private theorem inverse_change {τ : qbar →+* ℂ} {f : Puiseux Z qbar}
    {K G r ε : ℝ} (hb : Bill (fun _ : Z => 1) none τ (fun _ => K + 1) 0 G f)
    (hr : 0 < r) (hR : 2 * r ≤ exp (-(K + 1)))
    {x y : Z → ℂ} (hx : ∀ j, ‖x j‖ ≤ r)
    (he : 0 ≤ ε) (he' : ε < r) (hy : ∀ j, ‖x j - y j‖ ≤ ε) :
    Absolute τ y f ∧ ‖eval τ x f - eval τ y f‖ ≤ 2 * exp G / r * ε := by
  let p : Z → ℂ := fun _ => (exp (-(K + 1)) : ℂ)
  have radius (j : Z) : ‖p j‖ = exp (-(K + 1)) := by
    unfold p
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hp (j) : ‖p j‖ = rad (fun _ : Z => 1) (fun _ => K + 1) j := by
    rw [radius j]
    simp [rad]
  have ha := (absolute_norm_eval_le_of_bill_arch hb (z := p) (fun j => (hp j).le)).1
  have inside (z : Z → ℂ) (hz : z ∈ ball x r) (j : Z) : ‖z j‖ < ‖p j‖ := by
    have hsub : ‖z j - x j‖ < r := (norm_le_pi_norm (z - x) j).trans_lt
      (by rwa [mem_ball, dist_eq_norm] at hz)
    rw [radius j]
    exact (norm_le_norm_sub_add (z j) (x j)).trans_lt
      ((add_lt_add_of_lt_of_le hsub (hx j)).trans_le (by rw [← two_mul]; exact hR))
  have bound (z : Z → ℂ) (hz : z ∈ ball x r) :=
    absolute_norm_eval_le_of_bill_arch hb (z := z) (fun j => (inside z hz j).le.trans_eq (hp j))
  have hd : DifferentiableOn ℂ (fun z => eval τ z f) (ball x r) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply ha.holomorphic (inside z hz)
    intro i hi j _
    have hn : 0 ≤ i := by simpa only [add_zero] using hb.support i hi
    exact hn j
  have hm : Set.MapsTo (fun z => eval τ z f) (ball x r) (closedBall (eval τ x f) (2 * exp G)) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (bound z hz).2 (bound x (mem_ball_self hr)).2)
  have hxy : dist y x ≤ ε := by
    rw [dist_comm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg he).mpr (fun j => hy j)
  have hmem : y ∈ ball x r := mem_ball.mpr (hxy.trans_lt he')
  refine ⟨(bound y hmem).1, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hmem).trans
    (mul_le_mul_of_nonneg_left hxy (by positivity))

def inverseRate (Z : Type) [Fintype Z] (K : ℝ) : ℝ :=
  2 * exp (geo (fun _ : Z => 1) (fun _ => 1)) / exp (-chartDepth Z K 1)

private theorem inverse_radius (Z : Type) [Fintype Z] (K : ℝ) :
    2 * exp (-chartDepth Z K 1) ≤ exp (-(K + 1)) := by
  have he : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hg := geo_nonneg (fun _ : Z => 1) (h := fun _ => 1) (fun _ => one_pos)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, chartDepth]
  linarith only [hg]

variable {k R I T J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype J] {q : R →+* qbar} {η : I → Option Z}
    (l : Lift k q η) {entry : T → R} (D : Control l.map entry)
    {d : Axes J} {E : IntermediateField ℚ qbar} (u : Axes.Inputs d E Z)

private theorem Control.inverse_bill (τ : qbar →+* ℂ) {K : ℝ}
    (hK : D.slope (Emb.ofCompleted none τ) ≤ K) (i : D.T) :
    Bill (fun _ : Z => 1) none τ (fun _ => K + 1) 0
      (geo (fun _ : Z => 1) (fun _ => 1)) (sew Z qbar (D.w i)) := by
  let o := Emb.ofCompleted none τ
  have hb : Bill (fun _ : Z => 1) o.base o.cHom (fun _ => K + 1) 0
      (0 + o.arch (geo (fun _ : Z => 1) (fun _ => 1))) (sew Z qbar (D.w i)) := by
    refine bill_of_coeff _ o 0 (D.slope.nonneg o) (add_le_add hK le_rfl) ?_ ?_
    · intro m hm
      rw [add_zero]
      exact Classical.byContradiction (fun hn => hm (coeff_sew_of_not_nonneg _ hn))
    · intro m _
      rw [zero_add, add_zero]
      simpa only [Puiseux.depth, PNat.val_ofNat, Nat.cast_one, div_one, ← Finset.mul_sum]
        using D.estimate o i m
  rw [zero_add] at hb
  unfold o at hb
  rw [Emb.cHom_ofCompleted] at hb
  exact hb

/-- The same control gives an ordinary polydisc for the entire chart ring. -/
theorem Control.series_absolute (τ : qbar →+* ℂ) {K : ℝ}
    (hK : D.slope (Emb.ofCompleted none τ) ≤ K) {z : Z → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ exp (-(K + 1))) (x : R) : Absolute τ z (l.series x) := by
  refine Algebra.adjoin_induction
    (p := fun p _ => sew Z qbar p ∈ absoluteRing τ z) ?_ ?_ ?_ ?_ (D.generates x)
  · rintro _ ⟨i, rfl⟩
    refine (absolute_norm_eval_le_of_bill_arch (Control.inverse_bill l D τ hK i) (z := z) ?_).1
    intro j
    simpa [rad] using hz j
  · intro c
    change sew Z qbar (MvPowerSeries.C c) ∈ _
    rw [sew_C]
    exact absolute_C c
  · intro a b _ _ ha hb
    rw [map_add]
    exact (absoluteRing τ z).add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact (absoluteRing τ z).mul_mem ha hb

set_option maxHeartbeats 400000 in
/-- Compare the substituted lift to the ordinary Taylor evaluation at a
nearby tuple. The latter may be an analytic value with transcendental
coordinates. No new local sheet or roots are chosen. -/
theorem Control.read_dist (τ : qbar →+* ℂ) {K ε : ℝ}
    (hK : D.slope (Emb.ofCompleted none τ) ≤ K) {z : J → ℂ}
    (hw : Within (Emb.ofCompleted none τ) z u (chartDepth Z K 1))
    (he : 0 ≤ ε) (hε : ε < exp (-chartDepth Z K 1))
    (y : Z → ℂ) (hy : ∀ j, ‖eval τ z (u.val j) - y j‖ ≤ ε) (j : T) :
    ‖eval τ z (l.read u (entry j)) - eval τ y (l.series (entry j))‖ ≤ inverseRate Z K * ε := by
  let o := Emb.ofCompleted none τ
  obtain ⟨i, hi⟩ := D.includes j
  let f := sew Z qbar (D.w i)
  have hp (m) (hm : m ∈ f.support) : 0 ≤ m :=
    Classical.byContradiction (fun hn => hm (coeff_sew_of_not_nonneg _ hn))
  have hw' (a) : Absolute τ z (u.val a) ∧ termNorm τ z (u.val a) ≤ exp (-chartDepth Z K 1) := by
    have h := hw a
    rw [Emb.cHom_ofCompleted] at h
    exact h
  have hc : RunConv u.subst τ z f := by
    refine (runConv_centred (s := u.subst) (σ := τ) (z := z) (C := D.slope o)
      zero_le_one hp ((coeff_zero_sew _).trans (D.zero i)) ?_ (fun a _ => (hw' a).1) ?_).1
    · intro m _
      have h := D.estimate o i m
      rw [← Emb.norm_cHom] at h
      unfold o at h
      rw [Emb.cHom_ofCompleted] at h
      exact h
    · intro a
      rw [majPt, ite_eq_left (show a ∈ u.subst.moved from Finset.mem_univ a)]
      exact (hw' a).2.trans (Real.exp_le_exp.mpr (neg_le_neg (chartDepth_mono Z hK 1)))
  obtain ⟨ha, hv⟩ := hc.value (fun m hm a _ => hp m hm a)
  let x := subPt u.subst τ z
  have hval (a) : x a = eval τ z (u.val a) :=
    ite_eq_left (show a ∈ u.subst.moved from Finset.mem_univ a)
  have hx (a) : ‖x a‖ ≤ exp (-chartDepth Z K 1) := by
    rw [hval]
    exact (norm_tsum_le_tsum_norm (hw' a).1.summable).trans (hw' a).2
  obtain ⟨ha', hv'⟩ := inverse_change (Control.inverse_bill l D τ hK i) (Real.exp_pos _)
    (inverse_radius Z K) hx he hε (y := y) (fun a => by rw [hval]; exact hy a)
  have hs : l.series (entry j) = f + HahnSeries.C (q (entry j)) := by
    unfold f
    rw [hi, map_sub, sew_C, show MvPowerSeries.constantCoeff (l.map (entry j)) = q (entry j)
      from RingHom.congr_fun l.through.2 _, sub_add_cancel]
    rfl
  change ‖eval τ z (u.subst.run (l.series (entry j))) - _‖ ≤ _
  rw [hs, Subst.run_add, Subst.run_C, eval_add ha (absolute_C _), eval_add ha' (absolute_C _),
    eval_C, eval_C, add_sub_add_right_eq_sub, hv]
  exact hv'

end SectionConjecture.LogBound.LocalSplitting.Receiver
