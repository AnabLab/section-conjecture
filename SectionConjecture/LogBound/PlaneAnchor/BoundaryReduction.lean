import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods
import SectionConjecture.LogBound.PlaneAnchor.FaceContinuation
import SectionConjecture.LogBound.PlaneAnchor.GrowthTest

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
This needs further decomposition. -/
theorem calibrated_edge [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation]
    [Cell.Frames.PeriodBC] [Cell.HBFinite]
    (hi : Complex.I ∈ E) (D : P.ZeroSection) (g : Pass P.star.U.H (LegendreFamily.line E).H)
    (time : ∀ t, coord (g.lift t) = P.star.U.H.eval t (P.star.loc.ψ (P.p (MvPolynomial.X none))))
    (r : ∀ s, MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) (S.H.eval s)) :
    Nonempty (Calibration D g r) := by
  sorry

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
  sorry

include h C good per sound in
/-- C2.13 for trperiod, Lemma `lem:gen`. Vary the base on a plot with
all free coefficients zero, clear the poles of the algebraic connection
and restrict its tangential part. A constant second factor has zero
tangential derivative. This needs further decomposition. -/
theorem horizontal_limit (W : GL (Fin 2) ℂ) :
    ∃ ω : Matrix n n Ω[S.A⁄ℚ], LimitConnection.Tangential
      (fun s => (C.value s).val ⊗ₖ W.invᵀ) ω := by
  sorry

variable (v : SectionValues D V N U A) {g : Pass P.star.U.H (LegendreFamily.line E).H}
    (cal : Calibration D g v.ray)

include good per arith sound in
/-- C2.8 and C2.12 for trperiod, Lemma `lem:gen`. Compare the corrected rows
on a single lifted strip over each path. Read the two positive turns before
identifying inertia. Uniqueness of the untwisted unit limit fixes the
correction on each prescribed section ray. Use `cal.paths` on the same path.
This needs further decomposition. -/
theorem compare_boundary :
    ∃ H : Family (D.M.edge P.chart.smooth_t D.h0) (X.pull D.l)
        (cal.R.pull (g.comp D.l)) (cal.frames h.square hu C),
      ∀ s, let w := sectionRay D.square v.ray s
        (H.M (D.s.lift s) w).B = v.change s ∧ (H.M (D.s.lift s) w).C = cal.C _ w := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
