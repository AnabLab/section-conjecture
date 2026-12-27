import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Unramified.Basic
import SectionConjecture.LogBound.TraceCharts.DiskSheets

/-!
# Formal markings are the Taylor series of the sheets

Trmark 463–479 and 119–145. A marking at a point of the chart polydisk is a formal sheet: a
ring map from the algebra upstairs to power series in the increment along a line, lying over the
Taylor expansion of the base point. If the algebra is formally unramified (for example étale),
the marking is determined by its constant terms. So it is the Taylor series of the analytic
sheet through its centre (`DiskSheets.series_eq`) — this is how the marking is kept at the
centre. The Cauchy bounds of `DiskSheets.coeff_le` then make the formal marking converge
absolutely on the disk of the line, with one bound for all sheets (`DiskSheets.series_le`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric Filter Topology OAI.NumberTheory.Transcendence

variable {σ : Type} [Fintype σ]

/-- Taylor series at `0` along the line through `z` in the direction `v`, of a family of
points that is holomorphic along that line, as a ring map. -/
def lineSeries {B : Type} [CommRing B] (q : (σ → ℂ) → B →+* ℂ) (z v : σ → ℂ)
    (h : ∀ x, AnalyticAt ℂ (fun t : ℂ => q (z + t • v) x) 0) : B →+* PowerSeries ℂ :=
  (taylorSeriesHom 0).toRingHom.comp
    ((RingHom.pi fun t : ℂ => q (z + t • v)).codRestrict (analyticAtSubalgebra 0) h)

omit [Fintype σ] in
@[simp]
theorem lineSeries_apply {B : Type} [CommRing B] (q : (σ → ℂ) → B →+* ℂ) (z v : σ → ℂ)
    (h : ∀ x, AnalyticAt ℂ (fun t : ℂ => q (z + t • v) x) 0) (x : B) :
    lineSeries q z v h x = taylorSeries 0 fun t : ℂ => q (z + t • v) x :=
  rfl

/-- In complex power series, a series lies in the maximal ideal exactly when its constant term
vanishes. -/
theorem mem_maximalIdeal_powerSeries (f : PowerSeries ℂ) :
    f ∈ IsLocalRing.maximalIdeal (PowerSeries ℂ) ↔ PowerSeries.constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]

variable {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  {c : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → R →+* ℂ}

/-- Near `0` the line stays in the polydisk. -/
theorem eventually_line_mem_ball {z : σ → ℂ} (hz : z ∈ ball c ρ) (v : σ → ℂ) :
    ∀ᶠ t : ℂ in 𝓝 0, z + t • v ∈ ball c ρ := by
  have hc : Continuous fun t : ℂ => z + t • v := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hz)

namespace DiskSheets

variable (S : DiskSheets A c ρ p)
include S

/-- Each sheet is holomorphic along every line through a point of the polydisk. -/
theorem analyticAt_line (i : Fin (Module.finrank R A)) {z : σ → ℂ} (hz : z ∈ ball c ρ)
    (v : σ → ℂ) (a : A) : AnalyticAt ℂ (fun t : ℂ => S.b i (z + t • v) a) 0 := by
  have hl : AnalyticAt ℂ (fun t : ℂ => z + t • v) 0 := by fun_prop
  exact (S.holo i a _ (by simpa using hz)).comp_of_eq hl (by simp)

/-- **A formal marking is the Taylor series of its sheet.** Let `γ` be a formal sheet along
the line through `z` in the direction `v`: a ring map to power series lying over the Taylor
expansion of the base point, with the constant terms of the sheet `i` at `z`. If `A` is
formally unramified over `R`, then `γ` is the Taylor series of the sheet `i` along that line. -/
theorem series_eq [Algebra.FormallyUnramified R A] (i : Fin (Module.finrank R A))
    {z : σ → ℂ} (hz : z ∈ ball c ρ) (v : σ → ℂ) (γ : A →+* PowerSeries ℂ)
    (hγ : ∀ x, γ (algebraMap R A x) = taylorSeries 0 fun t : ℂ => p (z + t • v) x)
    (h0 : ∀ a, PowerSeries.constantCoeff (γ a) = S.b i z a) (a : A) :
    γ a = taylorSeries 0 fun t : ℂ => S.b i (z + t • v) a := by
  let T := lineSeries (S.b i) z v (S.analyticAt_line i hz v)
  let _ : Algebra R (PowerSeries ℂ) := (T.comp (algebraMap R A)).toAlgebra
  have hbase (x : R) : γ (algebraMap R A x) = T (algebraMap R A x) := by
    rw [hγ, lineSeries_apply]
    refine taylorSeries_congr ?_
    filter_upwards [eventually_line_mem_ball hz v] with t ht
    exact (S.above i ht x).symm
  let g₁ : A →ₐ[R] PowerSeries ℂ := { γ with commutes' := hbase }
  let g₂ : A →ₐ[R] PowerSeries ℂ := { T with commutes' := fun _ => rfl }
  have hI : ⨅ n, IsLocalRing.maximalIdeal (PowerSeries ℂ) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have h := Algebra.FormallyUnramified.ext_of_iInf _ hI (g₁ := g₁) (g₂ := g₂) fun x => by
    rw [Ideal.Quotient.eq, mem_maximalIdeal_powerSeries, map_sub]
    change PowerSeries.constantCoeff (γ x) - PowerSeries.constantCoeff (T x) = 0
    rw [h0, lineSeries_apply, constantCoeff_taylorSeries]
    simp
  exact congrArg (fun g : A →ₐ[R] PowerSeries ℂ => g a) h

/-- **The formal marking converges on the disk of the line.** Under the hypotheses of
`series_eq`, with one bound `M` on all points of the fibres and a closed disk of radius `r`
about `z` in the direction `v` inside the polydisk, the coefficients of `γ a` are at most
`M / r ^ n`. So for `‖t‖ < r` the series converges absolutely, with sum at most
`M / (1 - ‖t‖ / r)`. -/
theorem series_le [Algebra.FormallyUnramified R A] (i : Fin (Module.finrank R A))
    {z : σ → ℂ} (hz : z ∈ ball c ρ) (v : σ → ℂ) (γ : A →+* PowerSeries ℂ)
    (hγ : ∀ x, γ (algebraMap R A x) = taylorSeries 0 fun t : ℂ => p (z + t • v) x)
    (h0 : ∀ a, PowerSeries.constantCoeff (γ a) = S.b i z a) {a : A} {M r : ℝ}
    (hM : ∀ w ∈ ball c ρ, ∀ φ : A →+* ℂ, (∀ x, φ (algebraMap R A x) = p w x) → ‖φ a‖ ≤ M)
    (hr : 0 < r) (hzr : ‖z - c‖ + r * ‖v‖ < ρ) {t : ℂ} (ht : ‖t‖ < r) :
    (∀ n, ‖PowerSeries.coeff n (γ a)‖ ≤ M / r ^ n) ∧
      Summable (fun n => ‖PowerSeries.coeff n (γ a)‖ * ‖t‖ ^ n) ∧
      ∑' n, ‖PowerSeries.coeff n (γ a)‖ * ‖t‖ ^ n ≤ M / (1 - ‖t‖ / r) := by
  have hc (n : ℕ) : ‖PowerSeries.coeff n (γ a)‖ ≤ M / r ^ n := by
    rw [S.series_eq i hz v γ hγ h0 a]
    exact S.coeff_le hM i hr hzr n
  have hq0 : 0 ≤ ‖t‖ / r := by positivity
  have hq1 : ‖t‖ / r < 1 := (div_lt_one hr).mpr ht
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hc 0).trans_eq (by simp))
  have hle (n : ℕ) : ‖PowerSeries.coeff n (γ a)‖ * ‖t‖ ^ n ≤ M * (‖t‖ / r) ^ n := by
    calc ‖PowerSeries.coeff n (γ a)‖ * ‖t‖ ^ n ≤ M / r ^ n * ‖t‖ ^ n :=
          mul_le_mul_of_nonneg_right (hc n) (by positivity)
      _ = M * (‖t‖ / r) ^ n := by rw [div_pow]; ring
  have hg : HasSum (fun n => M * (‖t‖ / r) ^ n) (M * (1 - ‖t‖ / r)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left M
  have hs : Summable (fun n => ‖PowerSeries.coeff n (γ a)‖ * ‖t‖ ^ n) :=
    hg.summable.of_nonneg_of_le (fun n => by positivity) hle
  refine ⟨hc, hs, ?_⟩
  rw [div_eq_mul_inv]
  exact hs.tsum_le_of_sum_le fun s =>
    (Finset.sum_le_sum fun n _ => hle n).trans (sum_le_hasSum s (fun n _ => by positivity) hg)

end DiskSheets

end
end SectionConjecture.LogBound.TraceCharts
