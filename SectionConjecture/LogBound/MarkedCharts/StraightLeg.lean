import SectionConjecture.LogBound.TraceCharts.EtaleLift
import SectionConjecture.LogBound.MarkedCharts.AdaptedBottom
import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcSamples
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Segment

/-!
# The straight σ-direction on the moving chart

The point of the spread is fixed through the specialization disc.
In the adapted coordinates of trmark 226–231 the holomorphic lift is
straight. On a seed face using those coordinates the marking obtained
by continuation is the one used by the moving-cusp estimates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MovingChart

open OAI.AlgebraicGeometry.ZilberPink HodgeMetric Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial
open scoped unitInterval

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
  {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)
  {ι : Type} (e : ι ≃ Fin (g + 1))

/-- The σ-direction in the indexing of the seed. -/
def axis (i : ι) : ℂ := if e i = 0 then 1 else 0

theorem norm_axis_le [Fintype ι] : ‖axis e‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  unfold axis
  split <;> simp

/-- Read the adapted coordinates on the point of the moving chart. -/
def position (z : D.R →+* ℂ) (i : ι) : ℂ := z (D.u (e i))

/-- Straightness holds over each complex spread point. It does not require
a product chart, or even an algebraic point. -/
theorem position_eq (x : A.R →+* ℂ) (z : D.R →+* ℂ) (s : ℂ)
    (hz : ∀ t, z (D.ψ t) = eval₂ x s t) :
    D.position e z = D.position e (x.comp D.ev) + s • axis e := by
  funext i
  have h (t : A.R[X]) : (x.comp D.ev) (D.ψ t) = x (eval 0 t) :=
    congrArg x (RingHom.congr_fun D.zero t)
  simp only [position, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis]
  cases hi : e i using Fin.cases <;> simp only [u, Fin.cases_zero, Fin.cases_succ,
    hz, h, eval₂_X, eval_X, eval₂_C, eval_C, map_zero, Fin.succ_ne_zero] <;> simp

/-- A continued marking over the straight readings has the pinned endpoint. -/
theorem leg_eq_of_path {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F] [Fintype ι]
    (B : BoundaryPair F ι) (x : A.R →+* ℂ) {y y' : B.D.Mark}
    (hy : center B y = D.position e (x.comp D.ev))
    (s : ℂ) (z : I → D.R →+* ℂ) (hz : ∀ i t, z i (D.ψ t) = eval₂ x ((i : ℝ) * s) t)
    (P : Path y y') (hP : ∀ i, center B (P i) = D.position e (z i)) :
    leg B y (axis e) s = y' :=
  leg_eq B _ _ _ _ P fun i => by rw [hP, hy, D.position_eq e x _ _ (hz i)]

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]
  (X : HodgeEstimate n) (r : X.ι ≃ Fin (g + 1))

/-- The chart position at the actual analytic lift is the endpoint used
in `Good.dance` for each reference marking. -/
theorem walk_position {d : ℕ} (h : X.Good d) {y : X.B.D.Mark} {u : ℝ} (hr : X.Ready y u)
    (x : A.R →+* ℂ) (hy : center X.B y = D.position r (x.comp D.ev))
    {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u))) (z : D.R →+* ℂ)
    (hz : ∀ t, z (D.ψ t) = eval₂ x s t) :
    center X.B (X.walk y (axis r) s) = D.position r z := by
  have ha := (norm_axis_le r).trans (Real.one_le_exp (zero_le_one.trans hr.one_le))
  rw [D.position_eq r x _ _ hz, ← hy]
  exact (h.neighborhood hr ha s hs).1

open TraceCharts.EtaleLift Filter Topology

variable {κ : Type} [Fintype κ]

omit [Tangent.Current] in
/-- The same radius works at every argument of the compact subchart.
A single analytic branch at each argument is used for the entire disc. -/
theorem compact_lifts (x : (κ → ℂ) → A.R →+* ℂ) (K : Set (κ → ℂ)) (hc : IsCompact K)
    (hx : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ∀ r, AnalyticAt ℂ (fun z => x z r) w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∃ b : ℂ → D.R →+* ℂ, b 0 = (x z).comp D.ev ∧
      ∀ s : ℂ, ‖s‖ ≤ δ → (∀ t, b s (D.ψ t) = eval₂ (x z) s t) ∧
        ∀ r, AnalyticAt ℂ (fun u => b u r) s := by
  have : Algebra.Etale A.R[X] D.R := D.etale
  let P (δ : ℝ) (z : κ → ℂ) := ∃ b : ℂ → D.R →+* ℂ, b 0 = (x z).comp D.ev ∧
      ∀ s : ℂ, ‖s‖ ≤ δ → (∀ t, b s (D.ψ t) = eval₂ (x z) s t) ∧
        ∀ r, AnalyticAt ℂ (fun u => b u r) s
  have small : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K, P δ z := by
    apply hc.eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨a, ha, h0, _⟩ := exists_movingLift D.ev D.zero (hx z hz)
    have hprod : Continuous (fun w : ℂ × (κ → ℂ) => extend w.2 w.1) := by
      refine continuous_pi fun o => ?_
      cases o <;> simp [extend] <;> fun_prop
    have hp := (hprod.tendsto (0, z)).eventually ha
    rw [nhds_prod_eq] at hp
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hp
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
    have he : ∀ᶠ w : ℝ × (κ → ℂ) in 𝓝 (0, z), w.1 < ε :=
      (continuous_fst.tendsto _).eventually (gt_mem_nhds hε)
    have hv := (continuous_snd.tendsto ((0 : ℝ), z)).eventually (show ∀ᶠ t in 𝓝 z, t ∈ V from hV)
    have ho := (continuous_snd.tendsto ((0 : ℝ), z)).eventually h0
    filter_upwards [he, hv, ho] with w hw hv' ho'
    refine ⟨fun s => a (extend w.2 s), ho', fun s hs => ?_⟩
    have hsU : s ∈ U := hεU (by rw [Metric.mem_closedBall, dist_zero_right]; exact hs.trans hw.le)
    have hs' := hUV (show (s, w.2) ∈ U ×ˢ V from ⟨hsU, hv'⟩)
    refine ⟨hs'.1, fun t => (hs'.2 t).comp (f := extend w.2) ?_⟩
    apply analyticAt_pi_iff.mpr
    intro i
    cases i <;> simp [extend] <;> first | exact analyticAt_const | exact analyticAt_id
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_nhdsWithin.and
    (small.filter_mono nhdsWithin_le_nhds)) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi 0 ∧
      ∀ z ∈ K, P δ z).exists
  exact ⟨δ, hδ, h⟩

/-- On a compact subchart take a common radius, with a single analytic
branch for the whole disc at each centre. Every radial segment in the
disc then lifts from a ready mark to the exact endpoint of the cusp
estimate. -/
theorem compact_legs {d : ℕ} (h : X.Good d) (u : ℝ)
    (x : (κ → ℂ) → A.R →+* ℂ) (K : Set (κ → ℂ)) (hc : IsCompact K)
    (hx : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ∀ t, AnalyticAt ℂ (fun z => x z t) w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∃ b : ℂ → D.R →+* ℂ, b 0 = (x z).comp D.ev ∧
      ∀ s : ℂ, ‖s‖ ≤ δ → (∀ t, b s (D.ψ t) = eval₂ (x z) s t) ∧
        (∀ t, AnalyticAt ℂ (fun v => b v t) s) ∧
        ∀ y : X.B.D.Mark, X.Ready y u → center X.B y = D.position r (b 0) →
          ∃ P : Path y (X.walk y (axis r) s),
            ∀ i, center X.B (P i) = D.position r (b ((i : ℝ) * s)) := by
  obtain ⟨δ, hδ, hb⟩ := D.compact_lifts x K hc hx
  refine ⟨min δ (Real.exp (-(X.K * u)) / 2), lt_min hδ (by positivity), fun z hz => ?_⟩
  obtain ⟨b, h0, hdisc⟩ := hb z hz
  refine ⟨b, h0, fun s hs => ?_⟩
  obtain ⟨hsδ, hsK⟩ := le_min_iff.mp hs
  refine ⟨(hdisc s hsδ).1, (hdisc s hsδ).2, fun y hr hy => ?_⟩
  rw [h0] at hy
  have small (i : I) : ‖((i : ℝ) : ℂ) * s‖ ≤ ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg i.property.1]
    exact mul_le_of_le_one_left (norm_nonneg s) i.property.2
  have line (i : I) : D.position r (b ((i : ℝ) * s)) =
      center X.B y + ((i : ℝ) * s) • axis r := by
    rw [hy, D.position_eq r (x z) _ _ (hdisc _ ((small i).trans hsδ)).1]
  obtain ⟨P, hP⟩ := leg_point X.B y (axis r) s (fun i => by
    have hlt := (small i).trans_lt (hsK.trans_lt (half_lt_self (Real.exp_pos _)))
    rw [← line, ← D.walk_position X r h hr (x z) hy hlt _ (hdisc _ ((small i).trans hsδ)).1]
    exact X.B.face.good_coord _)
  exact ⟨P, fun i => (hP i).trans (line i).symm⟩

end SectionConjecture.LogBound.MarkedCharts.MovingChart
