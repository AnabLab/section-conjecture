import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.PlaneAnchor.EulerResidue
import SectionConjecture.LogBound.PlaneAnchor.PlaneEuler
import SectionConjecture.LogBound.PlaneAnchor.PlaneFraction
import SectionConjecture.LogBound.PlaneAnchor.EulerFace
import SectionConjecture.LogBound.PlaneAnchor.PlotThrough
import SectionConjecture.LogBound.PlaneAnchor.PeriodOverlap
import SectionConjecture.LogBound.PlaneAnchor.SheetDerivative
import SectionConjecture.LogBound.PlaneAnchor.ChartAnalytic
import SectionConjecture.LogBound.PlaneAnchor.StripFace
import SectionConjecture.LogBound.PlaneAnchor.TimeSlice
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# The transverse residue in the adapted rows

The supplied section restricts the defining denominator to a unit on
the full face. In each chart use the original smooth marking, recording
a change of rows at the centre. The Euler equation and cancellation of
the poles apply in this marking. The same change then recovers the
residue equation for the prescribed nilpotent and the prescribed limit.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Transverse

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients FlagGeneration.CurveDetection
open MarkedStrip
open scoped KaehlerDifferential Matrix.Norms.Elementwise

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

/-- The chart unit remains a unit after applying the supplied face map. -/
theorem fraction (D : P.ZeroSection) : P.FaceFraction := by
  apply P.face_fraction
  rw [← D.hρ]
  let := P.p.toRingHom.toAlgebra
  have := P.away
  exact (IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) f).map D.ρ

omit [Finite ι] [Finite τ] in
/-- On all connected changes of marking, only the periods need be continuous. -/
theorem derivative (good : X.Good) (per : X.P = V.P) : SheetLaw V := by
  have h : ∃ ω, V.Fits ω := by
    refine ⟨X.omega, ?_⟩
    unfold Panel.Fits
    rw [← per]
    exact good.fits
  exact sheet_derivative V V.conn (Classical.epsilon_spec h)
    (fun a b e ha hb => period_overlap V a b e ha hb)

omit [Fintype n] [DecidableEq n] in
/-- The regular coefficients on each transverse disk determine one
matrix over the whole face, by entrywise polynomial division. -/
theorem descent (D : Hall) : DescentLaw D n := by
  intro G T hc he rat
  have entry (i j : n) : ∃ a : D.A, ∀ s : D.Pt, s a = T s 0 i j := by
    obtain ⟨p,q,k,hq,h⟩ := rat i j
    obtain ⟨_,a,_,_,ha⟩ := algebraic_face (fun s : D.Pt => s.toRingHom)
      (fun _ hz => hall_ext (S := D) fun s => (hz s).trans (map_zero s.toRingHom).symm)
      p q k hq (fun s w => T s w i j) (fun s => T s 0 i j)
      (fun s => (hc s i j).continuousWithinAt) (fun s => by
        filter_upwards [h s, he s] with w hw heq
        rw [heq]
        exact hw)
    exact ⟨a,ha⟩
  choose R hR using entry
  exact ⟨Matrix.of R, fun s => Matrix.ext fun i j => hR i j s⟩

/-- Put the local boundary expansion into the original smooth marking.
At s use the point with ring map s ∘ D.ρ. On a neighbourhood of (s,0)
evaluate the polynomial variables at the free coordinates and the time,
then extend to the localization at f by continuity, as in
PlaneChart.exists_zero_slice. Apply h.expansion and choose its mark for
each logarithm. If its change of rows is B, take T.N = B⁻¹ N B and
T.U = B⁻¹ W. The two identities below retain that one B. -/
theorem at_face (D : P.ZeroSection) (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (s : (polyChart S τ).H.Pt) :
    ∃ T : MarkedStrip V (s, (0 : ℂ)) Prod.snd,
      P.Located T.mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst) (s, 0) Prod.snd ∧
      ∃ B : GL n ℂ, N.map φ * B.val = B.val * T.N.map φ ∧
        U (D.π.pt s) = B.val * T.U (s, 0) := by
  sorry

/-- The regular matrix is analytic along the transverse disk. Away from
zero choose a local logarithm of time and apply chart_analytic with all
other coordinates fixed. Lift through a mark by plot_through. The period
formula gives continuity of the chosen sheet periods, so derivative
compares them with the smooth plot even if the marks jump. Multiply by
1 minus the logarithm times the nilpotent and use continuity at zero to
remove the puncture. -/
theorem time_regular (sound : Continuous V.P) (law : SheetLaw V)
    (s : (polyChart S τ).H.Pt) (T : MarkedStrip V (s, (0 : ℂ)) Prod.snd)
    (located : P.Located T.mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst) (s, 0) Prod.snd) :
    ∀ i j, AnalyticAt ℂ (fun w => T.U (s, w) i j) 0 := by
  sorry

/-- The continued marking detects invertibility at every base point. -/
theorem units (C : Continued S.H N U) (x : S.H.Pt) : IsUnit (U x) := by
  obtain ⟨s, rfl⟩ := S.H.surjective x
  have h := (C.value s).isUnit
  rw [C.eq s] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_right
    (by rw [← Matrix.det_mul]; exact (Matrix.isUnit_iff_isUnit_det _).mp h))

/-- Apply the Euler equation on all strips and restore the chosen rows. -/
theorem residue (h : P.Boundary V N U) (sound : Continuous V.P)
    (good : X.Good) (per : X.P = V.P) (C : Continued S.H N U) (D : P.ZeroSection) :
    ∃ R : Matrix n n (polyChart S τ).H.A, ∀ u,
      N.map φ * U (S.H.loc (D.π.lift u)) = tatePeriod •
        (U (S.H.loc (D.π.lift u)) * R.map ((polyChart S τ).H.eval u)) := by
  choose T loc rel using at_face D h (units C)
  have law := derivative good per
  obtain ⟨R, eqn⟩ := plane_residue T loc
    (fun s => time_regular sound law s (T s) (loc s))
    sound plot_through law (fun A hA => euler_face A hA tatePeriod tatePeriod_ne_zero)
    (descent _) P.chart_analytic P.euler_scalar (fraction D)
  refine ⟨R,fun u => ?_⟩
  obtain ⟨B,hB,hU⟩ := rel ((polyChart S τ).H.loc u)
  rw [D.π.loc_lift, hU, ← Matrix.mul_assoc, hB, Matrix.mul_assoc, eqn u,
    Matrix.mul_smul, Matrix.mul_assoc]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Transverse
