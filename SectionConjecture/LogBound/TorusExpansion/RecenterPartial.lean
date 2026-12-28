import OAI.NumberTheory.ShaAV.Analytic.At
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Partial derivatives of a recentered logarithm

On a smaller disc, finite polynomial truncations approximate the sum
uniformly. Cauchy's coefficient bound at a point of that disc gives
coefficientwise convergence of the translated series. After differentiation
the finite sets of monomials are pulled back by adding a unit multi-index.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries Filter

variable {ι : Type} [Finite ι] {w : World} {r : ι → ℝ} {x : ι → ℂ}
    {F : MvPowerSeries ι ℂ}

private theorem limit_recenter (hf : w.Converges r F) (hx : x ∈ w.disc r) (d : ι →₀ ℕ) :
    w.Limit atTop (fun t => coeff d (w.seriesAt (fun y => (World.truncPoly t F).eval y) x))
      (coeff d (w.seriesAt (w.sum F) x)) := by
  obtain ⟨s, hs, hxs⟩ := w.exists_disc hx
  obtain ⟨a, ha, move⟩ := w.disc_open hxs
  have hg : w.Analytic s (w.sum F) := hf.analytic.restrict (fun i => (hs i).le)
  apply World.limit_iff.mpr
  intro ε hε
  filter_upwards [hf.hasSeries.eventually_trunc hs
    (mul_pos hε (pow_pos ha d.degree))] with t ht
  have hp := w.analytic_poly s (World.truncPoly t F)
  have hb := (hp.sub hg).gaussAt (fun y hy => ht y (w.disc_subset_cdisc hy)) move
  have e := hb.coeff_uniform ha d
  rw [(hp.analyticAt hxs).seriesAt_sub (hg.analyticAt hxs), map_sub] at e
  exact le_of_mul_le_mul_right e (pow_pos ha _)

private theorem partial_eval (x : ι → ℂ) (i : ι) (p : MvPolynomial ι ℂ) :
    let v := fun j => C (x j) + (X j : MvPowerSeries ι ℂ)
    pderiv i (p.aeval v) = (MvPolynomial.pderiv i p).aeval v := by
  intro v
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Derivation.map_algebraMap, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    have hv : pderiv i (v j) = (MvPolynomial.pderiv i (MvPolynomial.X j :
        MvPolynomial ι ℂ)).aeval v := by
      by_cases h : j = i
      · subst j
        simp [v]
      · rw [MvPolynomial.pderiv_X_of_ne h, map_zero]
        simp only [v, map_add, pderiv_C, pderiv_X_of_ne h, zero_add]
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X]
    rw [Derivation.leibniz, hp, hv, smul_eq_mul, smul_eq_mul]
    ring

private theorem partial_recenter_poly (w : World) (x : ι → ℂ) (i : ι) (p : MvPolynomial ι ℂ) :
    pderiv i (w.seriesAt (fun y => p.eval y) x) =
      w.seriesAt (fun y => (MvPolynomial.pderiv i p).eval y) x := by
  have e (q : MvPolynomial ι ℂ) : w.seriesAt (fun y => q.eval y) x =
      q.aeval (fun j => C (x j) + (X j : MvPowerSeries ι ℂ)) :=
    (w.hasSeriesAt_aeval q (fun j => w.hasSeriesAt_apply x j)).seriesAt_eq
  rw [e, e]
  exact partial_eval x i p

omit [Finite ι] in
private theorem partial_trunc (F : MvPowerSeries ι ℂ) (i : ι)
    (h : Function.Injective (fun d : ι →₀ ℕ => d + Finsupp.single i 1))
    (t : Finset (ι →₀ ℕ)) :
    MvPolynomial.pderiv i (World.truncPoly t F) =
      World.truncPoly (t.preimage _ h.injOn) (pderiv i F) := by
  classical
  ext d
  rw [MvPolynomial.coeff_pderiv, World.coeff_truncPoly, World.coeff_truncPoly,
    coeff_pderiv]
  simp only [Finset.mem_preimage, ite_mul, zero_mul]

/-- At any interior point of a common disc of convergence, translating
and formally differentiating commute. -/
theorem pderiv_seriesAt_sum (i : ι) (hf : w.Converges r F)
    (hd : w.Converges r (pderiv i F)) (hx : x ∈ w.disc r) :
    pderiv i (w.seriesAt (w.sum F) x) = w.seriesAt (w.sum (pderiv i F)) x := by
  have hinj : Function.Injective (fun d : ι →₀ ℕ => d + Finsupp.single i 1) :=
    fun _ _ eq => add_right_cancel eq
  ext n
  rw [coeff_pderiv]
  have a := (limit_recenter hf hx (n + Finsupp.single i 1)).mul
    (World.limit_const (a := (n i : ℂ) + 1))
  have b := (limit_recenter hd hx n).comp (tendsto_finset_preimage_atTop_atTop hinj)
  apply a.unique
  apply b.congr
  filter_upwards with t
  rw [← partial_trunc F i hinj t, ← partial_recenter_poly, coeff_pderiv]

end SectionConjecture.LogBound.TorusExpansion
