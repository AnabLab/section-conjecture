import SectionConjecture.LogBound.LegendreBlock.CMInstalled
import SectionConjecture.LogBound.SeedEstimates.CuspLine
import SectionConjecture.LogBound.TateSeeds.TateTickets
import Mathlib.Tactic.Ring

/-!
# The Legendre multiplier and tickets on the original punctured line

Fxstart 10–44 and trmark 155–220. Fill the zero section of the same
cage that carries the integral CM block. The two holes at ±i make
the remaining Legendre denominator a unit. Keep the prescribed ray,
so the endpoints in the ticket comparison are its actual markings.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace SectionConjecture.LogBound.LegendreBlock.TateLanding

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Tangent FlagGeneration.CurveDetection Matrix
open PlaneAnchor.PlaneChart.Cubic MarkedCharts.HallFrames
open SeedEstimates SeedEstimates.GeneratingLine
open scoped Classical

variable {H : Hall} {C : Cage H}

/-- Extend i w to the filled cage as the edge parameter times the
constant unit i, retaining its exact value on the face. -/
theorem cage_coordinate (C : Cage H) (hi : Complex.I ∈ H.E) (hc : C.cusp)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (f : Pass C.W (line H.E).H)
    (hX : f.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w) :
    ∃ L : CurveAnchor.Legendre.Coordinate (CuspLine.edge C hc) f,
      (CuspLine.edge C hc).base L.u = algebraMap H.E H.A ⟨Complex.I,hi⟩ := by
  let A := CuspLine.filled C hc
  let i : H.E := ⟨Complex.I, hi⟩
  let j := algebraMap H.E H.A i
  let u := algebraMap H.E A.B i
  have nz : i ≠ 0 := fun h => Complex.I_ne_zero (congrArg Subtype.val h)
  have nj : j ≠ 0 := ((isUnit_iff_ne_zero.mpr nz).map (algebraMap H.E H.A)).ne_zero
  have base (r : H.E) :
      A.retraction (algebraMap H.E A.B r) = algebraMap H.E H.A r := by
    rw [IsScalarTower.algebraMap_apply H.E H.A A.B, A.retraction_base]
  have loc (r : H.E) :
      CuspLine.puncture C hc (algebraMap H.E A.B r) = algebraMap H.E C.B r := by
    rw [IsScalarTower.algebraMap_apply H.E H.A A.B,
      IsScalarTower.algebraMap_apply H.E H.A C.B]
    exact CuspLine.puncture_base C hc _
  have plus : IsUnit (A.w - u) := by
    unfold u
    rw [IsScalarTower.algebraMap_apply H.E H.A A.B]
    exact A.w_clear j (Finset.mem_erase.mpr ⟨nj, pos⟩)
  have minus : IsUnit (A.w + u) := by
    have h := A.w_clear (-j) (Finset.mem_erase.mpr ⟨neg_ne_zero.mpr nj, neg⟩)
    rw [map_neg, sub_neg_eq_add] at h
    unfold u
    rw [IsScalarTower.algebraMap_apply H.E H.A A.B]
    exact h
  have square : u ^ 2 = -1 := by
    have ii : i ^ 2 = -1 := Subtype.ext Complex.I_sq
    unfold u
    rw [← map_pow, ii, map_neg, map_one]
  have away : IsUnit ((A.w * u) ^ 2 - 1) := by
    have factor : (A.w * u) ^ 2 - 1 = -((A.w + u) * (A.w - u)) := by
      rw [mul_pow, ← sq_sub_sq, square]
      ring
    rw [factor]
    exact (minus.mul plus).neg
  have product : CuspLine.puncture C hc (A.w * u) = f.ψ ((line H.E).X ()) := by
    rw [map_mul, show CuspLine.puncture C hc A.w = C.w from CuspLine.puncture_w C hc,
      show CuspLine.puncture C hc u = algebraMap H.E C.B i from loc i, hX, mul_comm]
  refine ⟨⟨algebraMap H.E A.B, ?_, ?_, u,
    (isUnit_iff_ne_zero.mpr nz).map (algebraMap H.E A.B), away, product⟩, base i⟩
  · intro x r
    change x (A.retraction (algebraMap H.E A.B r)) = _
    rw [base]
    exact x.commutes r
  · exact fun r => (loc r).trans (f.comm r).symm

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → H.Pt}

/-- Retain the marked CM action, location and loop condition. -/
def Calibration (p : Placement C P (fun t => (π t).toRingHom))
    (V : Coeff (line H.E).H Ix) (f : Pass C.W (line H.E).H)
    (s : (line H.E).H.Mark) (J : LegendreFamily.Square ℚ) : Prop :=
  coord s = Complex.I ∧ f.ψ ((line H.E).X () ^ 2) = -(C.w ^ 2) ∧
    (∀ x ∈ P.landing, (line H.E).H.loc s = (line H.E).H.loc (f.lift (p.mark x))) ∧
    CoversLoops (project (placed p) f) ∧
    J ^ 2 = -1 ∧ CMAt (V.P s).val J ∧ Returns V s J

/-- The panel, coefficient and pass are fixed before choosing an
exponent, an arithmetic route or a marked radial lift. -/
structure Actual (hi : Complex.I ∈ H.E)
    (p : Placement C P (fun t => (π t).toRingHom)) (hc : C.cusp) where
  V : Coeff (line H.E).H Ix
  spec : LegendreFamily.Spec V
  det : Determinant V
  aligned : Aligned V
  f : Pass C.W (line H.E).H
  projection : f.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w
  coordinate : CurveAnchor.Legendre.Coordinate (CuspLine.edge C hc) f
  face : (CuspLine.edge C hc).base coordinate.u = algebraMap H.E H.A ⟨Complex.I,hi⟩
  s : (line H.E).H.Mark
  J : LegendreFamily.Square ℚ
  calibration : Calibration p V f s J
  powers : ∀ a : ℕ, Installed p f V s J a

/-- Use the projection of the CM block itself on the filled cage. -/
theorem actual (C : Cage H) (hi : Complex.I ∈ H.E)
    (p : Placement C P (fun t => (π t).toRingHom))
    (hc : C.cusp) (aux : C.aux = 1)
    (pos : algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes)
    (neg : -algebraMap H.E H.A ⟨Complex.I,hi⟩ ∈ C.holes) :
    Nonempty (Actual hi p hc) := by
  obtain ⟨V, f, s, J, spec, det, aligned, point, X, square, -, anchor,
    loops, root, sign, stable, powers⟩ := installed C hi p hc aux pos neg
  obtain ⟨L, face⟩ := cage_coordinate C hi hc pos neg f X
  exact ⟨⟨V, spec, det, aligned, f, X, L, face, s, J,
    ⟨point, square, anchor, loops, root, sign, stable⟩, powers⟩⟩

namespace Actual

variable [Current] {hi : Complex.I ∈ H.E}
    {p : Placement C P (fun t => (π t).toRingHom)} {hc : C.cusp}
    (A : Actual hi p hc) (x : H.Pt) (ray : MarkedRay C.W (CuspLine.edge C hc) x.toRingHom)

/-- Only the rational correction is chosen. Both the ray and its
terminal mark remain definitionally the ones supplied by the caller. -/
theorem integral :
    ∃ B : GL Ix ℚ, Nonempty (IntegralCusp
      (⟨ray, B⟩ : CurveAnchor.Corrected (CuspLine.edge C hc) Ix x)
      (A.spec.good.integral.pull A.f)) := by
  obtain ⟨⟨b, B⟩, eq, cusp⟩ := actual_integral A.spec A.det
    A.aligned A.coordinate x ray
  change b = ray at eq
  subst b
  exact ⟨B, cusp⟩

open OAI.Analysis.Harmonic Schanuel SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates
open DigitWindows Groups Grid SeedEstimates.CuspRoute IntegralCusp
open scoped Grid Alphabet

/-- Choose a single split quotient on this ray before any list of
exponents or tickets. Its transpose reads the actual issued labels
under each change of endpoint marking. -/
theorem booked :
    ∃ (B : GL Ix ℚ) (S : IntegralCusp
      (⟨ray, B⟩ : CurveAnchor.Corrected (CuspLine.edge C hc) Ix x)
      (A.spec.good.integral.pull A.f)),
    ∀ {J : FI} (d : J.α → ℕ) {K : J.α → Region} {L : Region}
      (len : ∀ j, (K j).len = L.len) {s t : J.α → C.W.Mark}
      (l : ∀ j, C.W.loc (ray.lift 1) = C.W.loc (s j))
      (h : ∀ j, C.W.loc (ray.lift 1) = C.W.loc (t j)),
    (IntegralCusp.project A.spec A.f S d len l).comp (restore A.spec A.f S d len l) =
      AddMonoidHom.id _ ∧
    ∀ (r : H.Route x x) (j : J.α)
      {w : CuspRoute Unit} (F : ArithmeticSystem.TorsorFrame (powerIntegral A.spec A.f (d j)))
      {n : ℕ} (level : TableLevel w.M C (F.T n)) (size : (K j).len ≤ n)
      (pos : Fin (2 * d j + 1) ↪ Fin w.r.n)
      (col : Fin (2 * d j + 1) → Fin (2 * d j + 1) → Word (K j))
      (inside : ∀ i, (pos i).succ ≠ Fin.last w.r.n)
      (u v g : w.M.G),
    Carries (b := fullBand (d j) (K j)) (w := w) F level
      (between (l j) (h j) (ray.up ray r)) u v g →
    let table := sheetTable (b := fullBand (d j) (K j)) (w := w) F level size pos col
    let rows := Rows.ofTable (w := w) table inside
    let inc := (PairedData.pi (family d K)).tr (Band.regionWire L J)
    ∀ y, rows.main g (rows.main u (inc (IntegralCusp.project A.spec A.f S d len l) y j)) =
      rows.main v (inc (IntegralCusp.project A.spec A.f S d len h)
        (weights d (H.chi 2 r).val y) j) := by
  obtain ⟨B, ⟨S⟩⟩ := A.integral x ray
  refine ⟨B, S, ?_⟩
  intro J d K L len s t l h
  refine ⟨project_restore A.spec A.f S d len l, ?_⟩
  intro r j w F n level size pos col inside u v g carried
  exact booked_label A.spec A.f S d len l h r j (w := w) F level size pos col inside u v g carried

end Actual
end SectionConjecture.LogBound.LegendreBlock.TateLanding
end
