import SectionConjecture.LogBound.PlaneAnchor.TransverseStrip
import SectionConjecture.LogBound.PlaneAnchor.CubicCalibration
import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods
import SectionConjecture.LogBound.PlaneAnchor.BaseEquation
import SectionConjecture.LogBound.PlaneAnchor.FaceContinuation
import SectionConjecture.LogBound.PlaneAnchor.GrowthTest
import SectionConjecture.LogBound.PlaneAnchor.PlaneEndpoints

/-!
# Reduction of the full face link to marked boundary comparisons

For Lemma `lem:gen` of trperiod, use the degeneration in C2 of #2721.
The choices made on the strict section are used on its image in the
multiplier space, with a single Legendre comparison for both routes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

open GradedPolarizationLaws
local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

/-- C2.7–8 of #2721 for trperiod, Lemma `lem:gen`. Normalize the split cubic
over E at its two branches ±i. Use `calibrated_marked`, the invariant line
read on the finite cubic probes, and compare the same sector on all edges.
The scalar and the arithmetic line must use the same rational normalization.
Both normalizations are tied to the distinguished section ray. -/
theorem calibrated_edge [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation]
    [Cell.Frames.PeriodBC] [Cell.HBFinite]
    (hi : Complex.I ∈ E) (D : P.ZeroSection) (g : Pass P.star.U.H (LegendreFamily.line E).H)
    (time : ∀ t, coord (g.lift t) = P.star.U.H.eval t (P.star.loc.ψ (P.p (MvPolynomial.X none))))
    (r : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s)) :
    Nonempty (Calibration D g r) := by
  obtain ⟨Y, R, hb, hy, hs, hp, ha, v, hv, fix, loops⟩ := Cubic.split_class D g r hi time
  obtain ⟨F⟩ := CurveAnchor.Legendre.frame hy
  obtain ⟨H, hH⟩ := Cubic.time_coordinate D g time
  choose B change limit using Cubic.correct_ray D g F hp H hH
  obtain ⟨inertia, paths⟩ := Cubic.transports D g ha F H hH B change
  obtain ⟨j, l, hj, hj₀, hne, align, law⟩ :=
    Cubic.propagate (R := R) D g r F B inertia paths v hv fix loops
  obtain ⟨row, c, hc, zero, cycle⟩ := Cubic.real_cycle hb F hi
  obtain ⟨k, d, basis, step, hd, inv⟩ := Cubic.scaled_basis F j hj hj₀ row c hc zero cycle
  refine ⟨⟨R, hs, Y, hp, F, F.T, ?_, j, k, 1, basis, one_ne_zero, hj₀, ?_, F.A.C,
    algebraMap ℚ (polyChart S τ).H.A (1 / 3), ?_,
    Units.map (algebraMap E S.A).toMonoidHom (Units.mk0 d hd), ?_, B, limit, inertia,
    paths, l, hne, align, law⟩⟩
  · rw [pow_two]
    exact F.square_N
  · rw [one_smul]
    exact step
  · exact Cubic.residue F
  · exact Cubic.evaluate_scale F.A.C j d hd inv

variable (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (sound : Continuous V.P) (good : X.Good) (per : X.P = V.P)
    (arith : X.toArithmeticSystem = V.toArithmeticSystem)

include h hu sound in
/-- C2.12–13 of #2721 for trperiod, Lemma `lem:gen`. On chart overlaps use
a common logarithm and rational period shifts. Continue the adapted frames
along base markings by `continuous_face_marking`. The local turns are
identified by the same shifts. Normalize the continuation at the base mark. -/
theorem continue_base : Nonempty (Continued S.H N U) := by
  exact continued_of_patches hu h.base_patches

variable (C : Continued S.H N U)

include h C good per sound in
/-- C2.14 for trperiod, Lemma `lem:gen`. Apply the smooth growth test
on a lifted contour in one constant change of Betti marking. -/
theorem moderate_limit : Moderate C.value := by
  obtain ⟨c⟩ := Face.exists_contour
  obtain ⟨D, ⟨L⟩⟩ := CircleTest.on_disc P c
  obtain ⟨A, Y, base, analytic, read⟩ := CircleTest.global_change h C good per sound L
  have hV : Moderate V.P := per ▸ good.moderate
  have hA : Moderate (fun s => A * V.P s) := by
    intro J _ _ _ x hx ha g hg
    exact (Growth.pair_const A).mul (hV x hx ha g hg)
  have nil : IsNilpotent (N.map φ) :=
    ⟨2, by rw [sq, ← Matrix.map_mul, h.square, Matrix.map_zero _ (map_zero _)]⟩
  rw [← (show (fun s => Y s 0) = C.value from funext base)]
  intro J _ _ _ x hx ha g hg
  exact Face.moderate_center D L.arc (R := fun s => A * V.P s) hA _ nil Y analytic read x hx ha g hg

include h C good per sound in
/-- C2.13 for trperiod, Lemma `lem:gen`. Use transverse Euler differentiation
and pole cancellation on the full face. The algebraic residue is expressed
in the smooth de Rham coordinates before changing the Betti marking. -/
theorem transverse_limit (D : P.ZeroSection) :
    ∃ R : Matrix n n (polyChart S τ).H.A, ∀ u,
      N.map φ * U (S.H.loc (D.π.lift u)) = tatePeriod •
        (U (S.H.loc (D.π.lift u)) * R.map ((polyChart S τ).H.eval u)) := by
  exact Transverse.residue h sound good per C D

include h C good per sound in
/-- C2.13 for trperiod, Lemma `lem:gen`. Restrict the algebraic connection
to the zero section. The second factor is constant along every plot. -/
theorem horizontal_limit (W : GL (Fin 2) ℂ) :
    ∃ ω : Matrix n n Ω[S.A⁄ℚ], LimitConnection.Tangential
      (fun s => (C.value s).val ⊗ₖ W.invᵀ) ω := by
  choose ω hω using fun i j => BaseSlice.hit P (X.omega i j)
  refine ⟨Matrix.of ω, fun g => ?_⟩
  obtain ⟨T, B, loc, change⟩ := BaseSlice.strip h C g
  obtain ⟨hol, der⟩ := BaseSlice.parallel good per sound g T loc
  obtain ⟨G, cont, h₀, uniq⟩ := BaseSlice.removable T.U T.regular T.unit hol
  have eq : G 0 = (Matrix.of ω).map g.hit := by
    ext i j
    refine hω i j g (fun r => G r i j) (cont i j) ?_
    filter_upwards [der, uniq] with r hr unique
    obtain ⟨p, hp, hd⟩ := hr
    exact ⟨p, hp, congrArg (fun M : Matrix n n ℂ => M i j) (unique _ hd)⟩
  rw [eq] at h₀
  apply LimitConnection.TangentTensor.hasDeriv_kronecker
    (U := fun t => (C.value (g.pt t)).val) (g := g)
  refine ((IteratedPeriods.HasMatrixDerivAtZero.const (B.val.map φ)).mul h₀).congr change ?_
  rw [change.self_of_nhds, Matrix.zero_mul, zero_add, Matrix.mul_assoc]

variable (v : SectionValues D V N U A) {g : Pass P.star.U.H (LegendreFamily.line E).H}
    (cal : Calibration D g v.ray)

include good per arith sound in
/-- C2.8 and C2.12 for trperiod, Lemma `lem:gen`. Compare the corrected rows
on a single lifted strip over each path. Read the two positive turns before
identifying inertia. Uniqueness of the untwisted unit limit fixes the
correction on each prescribed section ray. Use `cal.paths` on the same path. -/
theorem compare_boundary :
    ∃ H : Family (D.M.edge P.chart.smooth_t D.h0) (X.pull D.l)
        (cal.R.pull (g.comp D.l)) (cal.frames h.square hu C),
      ∀ s, let w := sectionRay D.square v.ray s
        (H.M (D.s.lift s) w).B = v.change s ∧ (H.M (D.s.lift s) w).C = cal.C _ w := by
  have first (s : (polyChart S τ).H.Mark)
      (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) :
      ∃ B, Ends.Reads D X N U a B := by
    obtain ⟨B, _, _, ok, _⟩ := Ends.crossing h hu sound per arith D a a (.refl _)
    exact ⟨B, ok⟩
  choose B hB using first
  have turn (s) (a) := Ends.inertia h.square C
    (fun _ _ _ _ p _ _ ha hb => Ends.move h hu sound per arith ha hb p) (hB s a)
  have log (s) : (cal.frames h.square hu C s).D.val - 1 = N := by
    change 1 + N - 1 = N
    rw [add_sub_cancel_left]
  let M (s : (polyChart S τ).H.Mark)
      (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) :
      (cal.frames h.square hu C s).Lift (X.pull D.l) (cal.R.pull (g.comp D.l)) a := {
    B := B s a
    C := cal.C s a
    z := a.ray.z
    u := fun i => (1 - a.ray.z i • N.map φ) *
      ((B s a).val.map φ * ((X.pull D.l).P (a.lift i)).val)
    v := fun i => (1 - a.ray.z i • (cal.T.val - 1).map φ) *
      ((cal.C s a).val.map φ * ((cal.R.pull (g.comp D.l)).P (a.lift i)).val)
    left := by
      rw [log]
      exact Eventually.of_forall fun i => Ends.restore h.square _ _
    right := Eventually.of_forall fun i => Ends.restore (N := cal.T.val - 1) (by rw [← pow_two]; exact cal.sq) _ _
    limU := by
      change Tendsto _ _ (𝓝 (U (S.H.loc (D.π.lift s))))
      rw [D.π.loc_lift]
      exact hB s a
    limV := cal.limit s a
    plane := turn s a
    legendre := cal.inertia s a }
  have path (s t) (a b) (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
      ∃ q, p.Homotopic q ∧ Nonempty (PathLift (cal.frames h.square hu C) (M s a) (M t b) q) := by
    obtain ⟨q, hq, R, G, cont, reg, tr⟩ := Ends.move h hu sound per arith (hB s a) (hB t b) p
    refine ⟨q, hq, ⟨⟨R, cont, G, ?_, tr, cal.paths s t a b q⟩⟩⟩
    intro i m hm
    change _ = U (S.H.loc (D.π.lift m))
    rw [D.π.loc_lift, hm]
    exact reg i
  refine ⟨⟨M, cal.W, fun _ => rfl, path⟩, fun s => ⟨?_, rfl⟩⟩
  exact Ends.unique h.square hu (hB _ _) (Ends.section_reads per v s)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
