import SectionConjecture.LogBound.CurveAnchor.Residue
import SectionConjecture.LogBound.PlaneAnchor.LegendreColumn
/-!
# The bounded Legendre period at the split cusp

Choose a nonzero residue row in the original marking. The ratio of
the corresponding unbounded period to it tends to the cusp. Recover
the scale in the ground field using the fourth Eisenstein series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open SectionConjecture.LogBound.CurveAnchor.Legendre
open MixedTate.Elliptic

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {X : Panel 2 (line E).H Ix}

/-- The period lattice has a basis consisting of a rational multiple of
the bounded period and that multiple times a rational affine function of
the ratio. Only its fourth power is used. -/
def AdaptedLattice (t b r : ℂ) : Prop :=
  ∃ a d e : ℚ, a ≠ 0 ∧ 0 < d ∧ ∃ τ : UpperHalfPlane,
    (τ : ℂ) = d * r + e ∧
    IteratedPeriods.Legendre.g₂ t * ((a : ℂ) * b)^4 = (stdPair τ).g₂

/-- Recover the lattice at an individual smooth parameter. Reserved for oai-miner.
Use
`Legendre.periodRecovery.markings.pointwise` and a local period table
(`localSolutions_of_period_branches`) to write the first column as a
rational change of two actual periods. Clear the coefficients of the
bounded row, divide by their gcd and complete the primitive vector by
Bézout. Choose the sign of the complement to give positive imaginary
part. In this basis the ratio is a rational affine function of the old
one. Apply `LatticeScale.g₂` to the equality of lattices. -/
theorem adapted_lattice {t : ℂ} (U : GL Ix ℂ)
    (table : IteratedPeriods.Legendre.IsComparisonMatrix t (U⁻¹).val)
    (l : Ix → ℚ) (i : Ix) (hb : ((φ ∘ l) ᵥ* U.val) 0 ≠ 0)
    (hr : 0 < (U.val i 0 / ((φ ∘ l) ᵥ* U.val) 0).im) :
    AdaptedLattice t (((φ ∘ l) ᵥ* U.val) 0) (U.val i 0 / ((φ ∘ l) ᵥ* U.val) 0) := by
  sorry

/-- Recover the Tate scale in the given ground field. On a high open
half-plane the imaginary part of the ratio is positive. For each
rational triple the equation in `AdaptedLattice` is analytic there by
`std_g₂`. Countability and the identity principle give one triple
working throughout the half-plane. Take the limit at infinity using
the limit 1 of E₄ and g₂(0) = 4/3. Thus (2aB / tatePeriod)⁴ = 1.
All four roots lie in E by the hypothesis on i. -/
theorem lattice_limit (hi : Complex.I ∈ E) (b r : ℂ → ℂ) {B : ℂ} (ne : B ≠ 0)
    (lim : Tendsto b high (𝓝 B)) (top : Tendsto (fun z => (r z).im) high atTop)
    (hol : ∀ᶠ z in high, AnalyticAt ℂ b z ∧ AnalyticAt ℂ r z)
    (lattice : ∀ᶠ z in high, AdaptedLattice (Puiseux.q z ^ 2) (b z) (r z)) :
    ∃ c : E, c ≠ 0 ∧ B = tatePeriod * algebraMap E ℂ c := by
  sorry

private theorem top_inverse (m : ℂ → GL Ix ℂ) (z : ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun x => ((m x)⁻¹).val i j) z) (i : Ix) :
    AnalyticAt ℂ (fun x => (m x).val i 0) z := by
  let u x := ((m x)⁻¹).val
  have d : AnalyticAt ℂ (fun x => (u x).det) z := by
    simp only [det_fin_two]
    exact ((ha 0 0).mul (ha 1 1)).sub ((ha 0 1).mul (ha 1 0))
  have a : AnalyticAt ℂ (fun x => (u x).adjugate i 0) z := by
    simp only [adjugate_fin_two]
    fin_cases i
    · exact ha 1 1
    · exact (ha 1 0).neg
  refine ((d.inv ((m z)⁻¹).det_ne_zero).mul a).congr (Eventually.of_forall fun x => ?_)
  change ((u x).det)⁻¹ * (u x).adjugate i 0 = (m x).val i 0
  rw [← Ring.inverse_eq_inv', ← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.inv_def]
  unfold u
  rw [← Matrix.coe_units_inv, inv_inv]

private theorem branch_analytic (h : BettiBranches X) (F : Frame X) :
    ∀ᶠ z in high, ∀ i, AnalyticAt ℂ (fun x => (X.P (F.A.mark x)).val i 0) z := by
  filter_upwards [F.A.cont, high_nhds F.coord_eq] with z hc he
  obtain ⟨B, hz, hu⟩ := h (F.A.mark z)
  apply top_inverse (fun x => X.P (F.A.mark x)) z
  intro i j
  rw [he.self_of_nhds] at hz
  have av : AnalyticAt ℂ (fun x => Puiseux.q x ^ 2) z := by
    unfold Puiseux.q
    fun_prop
  have hb := IteratedPeriods.Legendre.periodRecovery.markings.analytic B i j _ hz
  refine (hb.comp (f := fun x => Puiseux.q x ^ 2) (x := z) av).congr ?_
  filter_upwards [hc.eventually hu, he] with x hx he'
  rw [he'] at hx
  exact (congrArg (fun M => M i j) hx).symm

/-- One of the rational residue rows has a nonzero limiting first period.
Use the first column of the residue rather than a rank calculation. -/
private theorem pick_row (F : Frame X) : ∃ i, (F.A.N * F.A.C.val) i 0 ≠ 0 := by
  by_contra! h
  rw [sector_residue F] at h
  have w : (-num 0).col 0 = 0 := by
    apply Matrix.mulVec_injective_of_isUnit F.A.C.isUnit
    rw [mulVec_zero]
    funext i
    exact (mul_eq_zero.mp (show tatePeriod * (F.A.C.val * (-num 0)) i 0 = 0
      from h i)).resolve_left tatePeriod_ne_zero
  have h1 := congrFun w 1
  norm_num [Matrix.col, num] at h1

private theorem row_limits (F : Frame X) (i : Ix)
    (hi : (F.A.N * F.A.C.val) i 0 ≠ 0) :
    let b z := (F.A.N * (X.P (F.A.mark z)).val) i 0
    let p z := (X.P (F.A.mark z)).val i 0
    Tendsto b high (𝓝 ((F.A.N * F.A.C.val) i 0)) ∧
    Tendsto (fun z => (p z / b z).im) high atTop := by
  intro b p
  have coord (s t : Ix) : Tendsto (fun z => F.A.reg z s t) high (𝓝 (F.A.C.val s t)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp F.A.limit s) t
  have e : ∀ᶠ z in high, b z = (F.A.N * F.A.reg z) i 0 ∧
      p z = F.A.reg z i 0 + z * b z := by
    filter_upwards [F.A.period] with z hz
    dsimp only [p, b]
    rw [hz, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      F.A.square, smul_zero, add_zero, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
    simp
  have hb : Tendsto b high (𝓝 ((F.A.N * F.A.C.val) i 0)) := by
    refine Tendsto.congr' (e.mono fun z hz => hz.1.symm) ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((coord 0 0).const_mul _).add ((coord 1 0).const_mul _)
  refine ⟨hb, ?_⟩
  have hh : Tendsto Complex.im high atTop := tendsto_comap
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp ((coord i 0).div hb hi)
  refine (hh.atTop_add hlim).congr' ?_
  filter_upwards [e, hb.eventually_ne hi] with z hz hne
  change z.im + (F.A.reg z i 0 / b z).im = (p z / b z).im
  rw [hz.2, add_div, mul_div_cancel_right₀ _ hne, Complex.add_im, add_comm]

/-- The bounded period in the original rational marking. -/
theorem bounded_period (h : BettiBranches X) (F : Frame X) (hi : Complex.I ∈ E) :
    ∃ (l : Ix → ℚ) (c : E), c ≠ 0 ∧ l ᵥ* F.N = 0 ∧
      Tendsto (fun y : ℝ =>
        ((φ ∘ l) ᵥ* (X.P (F.A.mark (y * Complex.I))).val) 0)
        atTop (𝓝 (tatePeriod * algebraMap E ℂ c)) := by
  obtain ⟨i, hne⟩ := pick_row F
  let U z := X.P (F.A.mark z)
  let b z := (F.A.N * (U z).val) i 0
  let r z := (U z).val i 0 / b z
  let l := F.N.row i
  have row (z : ℂ) : ((φ ∘ l) ᵥ* (U z).val) 0 = b z := by
    dsimp only [b]
    rw [← F.complex_N]
    rfl
  obtain ⟨lim, top⟩ := row_limits F i hne
  have hol : ∀ᶠ z in high, AnalyticAt ℂ b z ∧ AnalyticAt ℂ r z := by
    filter_upwards [branch_analytic h F, lim.eventually_ne hne] with z hz hz'
    have hb : AnalyticAt ℂ b z := by
      simp only [b, Matrix.mul_apply, Fin.sum_univ_two]
      exact (analyticAt_const.mul (hz 0)).add (analyticAt_const.mul (hz 1))
    exact ⟨hb, (hz i).div hb hz'⟩
  have lattice : ∀ᶠ z in high, AdaptedLattice (Puiseux.q z ^ 2) (b z) (r z) := by
    filter_upwards [F.coord_eq, lim.eventually_ne hne, top.eventually (eventually_gt_atTop 0)]
      with z eq hb hr
    obtain ⟨B, hz, e⟩ := h (F.A.mark z)
    have tbl : IteratedPeriods.Legendre.IsComparisonMatrix (Puiseux.q z ^ 2) ((U z)⁻¹).val := by
      unfold U
      rw [e.self_of_nhds, ← eq]
      exact B.comparison _ hz
    dsimp only [r]
    rw [← row]
    exact adapted_lattice (U z) tbl l i (by rw [row]; exact hb) (by rw [row]; exact hr)
  obtain ⟨c, hc, eq⟩ := lattice_limit hi b r hne lim top hol lattice
  refine ⟨l, c, hc, ?_, ?_⟩
  · funext j
    exact congrArg (fun M => M i j) F.square_N
  · rw [← eq]
    exact (show Tendsto b high _ from lim).comp
      (show Tendsto (fun y : ℝ => y * Complex.I) atTop high from imray_le_high)
      |>.congr' (Eventually.of_forall fun y => (row _).symm)

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
