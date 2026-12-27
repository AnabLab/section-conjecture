import SectionConjecture.LogBound.SeedEstimates.SweepRays
import SectionConjecture.LogBound.SeedEstimates.EndpointMark
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
# Local cost of changing the line, with the sector fixed

Fxgrid 31–47 and trcal 87–102. Adapt the aperture estimate in
OAI Transport/Continuation/Interpolation to the whole corrected
radial family. The orbit speed here is the lower exponent u.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open Schanuel Circuit Filter Metric
open scoped unitInterval Real UpperHalfPlane Topology

variable {O : VariationTuple} {φ : Transit.Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {r : ℝ}
    [Tangent.Current] {L : TensorBand} (V : TensorPresentation O L.n)

/-- The disk lift has the same return at every marked point. -/
private theorem carried {v : ℍ → ℂ} (hv : ∀ a, ‖v a‖ ≤ r) (cv : Continuous v)
    (h0 : v UpperHalfPlane.I = 0) (h : Clear f H r)
    (x : ℍ → O.Mark) (cx : Continuous x) (hx : x UpperHalfPlane.I = f.mark)
    (e : ∀ a j, (O.B j).open.coord ((O.U j).loc (x a j)) = point f H (v a) j 1)
    (z : ℍ) :
    V.tr (h.endpoint (hv z) (x z) (e z)).route = V.tr f.route := by
  let p := PathConnectedSpace.somePath UpperHalfPlane.I z
  let y (i : I) := x (p i)
  let q (j : O.J) : Path (f.mark j) (y 1 j) :=
    ⟨⟨fun i => y i j, (continuous_apply j).comp (cx.comp p.continuous)⟩,
      congrFun ((congrArg x p.source).trans hx) j, rfl⟩
  have d : ∀ i j, (O.B j).open.coord ((O.U j).loc (y i j)) = point f H (v (p i)) j 1 :=
    fun i => e _
  have eq := carry_path (v := v ∘ p) (fun i => hv _) (cv.comp p.continuous)
    ((congrArg v p.source).trans h0) h y d q (fun _ _ => rfl)
  suffices V.tr (h.endpoint (hv (p 1)) (x (p 1)) (e (p 1))).route = V.tr f.route by
    rwa [p.target] at this
  exact tr_carried V _ q eq

local notation "ⅈ" => Complex.I
attribute [local instance] Vec.Mission.holds

omit [Tangent.Current] in
private theorem aperture_point {ζ : ℂ} (small : ‖ζ‖ ≤ 1/8) :
    ∃ z : ℍ, Vec.aperture z = ζ ∧ 1/2 ≤ z.im ∧ dist (z : ℂ) ⅈ ≤ 4 * ‖ζ‖ := by
  obtain ⟨z, rfl⟩ := Vec.Mission.rotation.aperture_onto ζ (by linarith)
  have nz : ⅈ + (z : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith [z.im_pos]
  have eq : ‖ⅈ - (z : ℂ)‖ = ‖Vec.aperture z‖ * ‖ⅈ + (z : ℂ)‖ := by
    rw [Vec.aperture, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr nz)]
  have tri := norm_add_le (ⅈ + ⅈ) ((z : ℂ) - ⅈ)
  rw [show ⅈ + ⅈ + ((z : ℂ) - ⅈ) = ⅈ + z by ring, norm_sub_rev] at tri
  have bound : ‖ⅈ + (z : ℂ)‖ ≤ 4 := by
    nlinarith [norm_add_le ⅈ ⅈ, Complex.norm_I, norm_nonneg (ⅈ + (z : ℂ))]
  have near : ‖ⅈ - (z : ℂ)‖ ≤ 4 * ‖Vec.aperture z‖ := by
    rw [eq, mul_comm 4]
    exact mul_le_mul_of_nonneg_left bound (norm_nonneg _)
  refine ⟨z, rfl, ?_, by rwa [dist_comm, dist_eq_norm]⟩
  have := Complex.im_le_norm (ⅈ - (z : ℂ))
  simp at this
  linarith

variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {u e : ℝ} {N : ℕ}

omit [Tangent.Current] in
private theorem near (grid : PairingBounds L V.B W u e N)
    {v : ℂ → ℂ} (ha : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ v z)
    (x : ℍ → O.Mark) (cx : Continuous x)
    (d : ∀ z : ℍ, ∀ j, (O.B j).open.coord ((O.U j).loc (x z j)) = point f H (v z) j 1)
    {z : ℍ} (hz : 1/2 ≤ z.im) :
    dist (neon V W (x z)) (neon V W (x UpperHalfPlane.I)) ≤
      halfStep k u * dist (z : ℂ) ⅈ := by
  let y := x ∘ UpperHalfPlane.ofComplex
  have eq (b : ℍ) : y b = x b := by simp [y]
  unfold neon
  rw [← eq z, ← eq UpperHalfPlane.I]
  apply grid.near (F := V.F ∘ y) _ hz (by norm_num)
  intro b hb
  refine ⟨V.positive _, V.horizontal _ _
    (cx.continuousAt.comp (UpperHalfPlane.contMDiffAt_ofComplex (n := 0) hb).continuousAt) ?_⟩
  intro j
  refine Transit.hol (P := (O.B j).open) (fun a => analyticAt_const.congr
    (.of_forall fun w => (((O.U j).loc (y w j)).commutes a).symm)) (fun i => ?_)
  have ht : AnalyticAt ℂ (fun w => point f H (v w) j 1 i) b := by
    simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact analyticAt_const.add ((analyticAt_const.mul (ha b hb)).mul analyticAt_const)
  refine ht.congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hb] with w hw
  rw [show y w = x _ from eq ⟨w, hw⟩]
  exact congrFun (d ⟨w, hw⟩ j).symm i

/-- The actual marking on the generating line may differ from the
one produced by the disk lift. Use its own transport in rawSong. -/
theorem raw_comparison (grid : PairingBounds L V.B W u e N)
    (h : Clear f H r) (hr : 0 < r) (hw : ‖Puiseux.q τ‖ / r ≤ 1/8)
    (p : End f H (Puiseux.q τ)) :
    dist ((p.paid V).rawSong W L.R) ((V.value f).rawSong W L.R) ≤
      halfStep k u * (4 * (‖Puiseux.q τ‖ / r)) := by
  let v (z : ℂ) := Vec.aperture z * r
  have ha (z : ℂ) (hz : 0 < z.im) : AnalyticAt ℂ v z :=
    (Vec.Mission.rotation.aperture_hol hz).1.mul analyticAt_const
  have cv : Continuous (fun z : ℍ => v z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (ha _ z.2).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  have hv (z : ℍ) : ‖v z‖ ≤ r := by
    rw [show ‖v z‖ = _ from norm_mul .., Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_left hr.le
      (mem_ball_zero_iff.mp (Vec.Mission.rotation.aperture_bij.mapsTo z.2)).le
  have h0 : v UpperHalfPlane.I = 0 := by
    change Vec.aperture ⅈ * r = _
    rw [Vec.Mission.rotation.center, zero_mul]
  have size : ‖Puiseux.q τ / r‖ = ‖Puiseux.q τ‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨z, hit, high, small⟩ := aperture_point (size.trans_le hw)
  rw [size] at small
  have endpt : v z = Puiseux.q τ := (eq_div_iff (by exact_mod_cast hr.ne')).mp hit
  obtain ⟨x, cx, hx, d⟩ := h.lift_marks hv cv _ h0
  let q := h.endpoint (hv z) (x z) (d z)
  have change : (p.paid V).rawSong W L.R = (q.paid V).rawSong W L.R := by
    have aux (w : ℂ) (q : End f H w) (hw : w = Puiseux.q τ) :
        (p.paid V).rawSong W L.R = (q.paid V).rawSong W L.R := by
      subst w
      exact p.same_reading q V grid
    exact aux _ q endpt
  have tr : V.tr q.route = V.tr f.route := carried V hv cv h0 h x cx hx d z
  rw [change, q.raw V, tr, raw_direct, sonar, turn, direct_route, (color_iso _).dist_eq]
  change dist (neon V W (x z)) (neon V W f.mark) ≤ _
  rw [← hx]
  exact (near V grid ha x cx d high).trans
    (mul_le_mul_of_nonneg_left small (Real.exp_pos _).le)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
