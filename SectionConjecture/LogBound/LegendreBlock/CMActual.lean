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

/-- Raw choices for a calibrated pass, with the face coordinate dependent
on the map of punctured lines. -/
abbrev PassData (C : Cage H) (hc : C.cusp) :=
  Coeff (line H.E).H Ix ×
    (Σ f : Pass C.W (line H.E).H, CurveAnchor.Legendre.Coordinate (CuspLine.edge C hc) f) ×
    (line H.E).H.Mark × LegendreFamily.Square ℚ

/-- The panel, coefficient and pass are fixed before choosing an
exponent, an arithmetic route or a marked radial lift. -/
def Actual (hi : Complex.I ∈ H.E)
    (p : Placement C P (fun t => (π t).toRingHom)) (hc : C.cusp) :=
  { D : PassData C hc //
    LegendreFamily.Spec D.1 ∧ Determinant D.1 ∧ Aligned D.1 ∧
    D.2.1.1.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w ∧
    (CuspLine.edge C hc).base D.2.1.2.u = algebraMap H.E H.A ⟨Complex.I,hi⟩ ∧
    Calibration p D.1 D.2.1.1 D.2.2.1 D.2.2.2 ∧
    ∀ a : ℕ, Installed p D.2.1.1 D.1 D.2.2.1 D.2.2.2 a }

namespace Actual

variable {hi : Complex.I ∈ H.E} {p : Placement C P (fun t => (π t).toRingHom)}
    {hc : C.cusp} (A : Actual hi p hc)

/-- The original Legendre system. -/
abbrev V : Coeff (line H.E).H Ix := A.val.1

/-- The chosen pass before specialization. -/
abbrev f : Pass C.W (line H.E).H := A.val.2.1.1

/-- The coordinate on the filled cage. -/
abbrev coordinate : CurveAnchor.Legendre.Coordinate (CuspLine.edge C hc) A.f := A.val.2.1.2

/-- The common starting mark. -/
abbrev s : (line H.E).H.Mark := A.val.2.2.1

/-- The rational operator with the selected CM sign. -/
abbrev J : LegendreFamily.Square ℚ := A.val.2.2.2

/-- The system has the Legendre comparison data. -/
theorem spec : LegendreFamily.Spec A.V := A.property.1

/-- The determinant has inverse cyclotomic character. -/
theorem det : Determinant A.V := A.property.2.1

/-- The integral panel and the rational system agree. -/
theorem aligned : Aligned A.V := A.property.2.2.1

/-- The complex line is parametrized by i times the original variable. -/
theorem projection :
    A.f.ψ ((line H.E).X ()) = algebraMap H.E C.B ⟨Complex.I,hi⟩ * C.w :=
  A.property.2.2.2.1

/-- The coordinate at the face has unit i. -/
theorem face :
    (CuspLine.edge C hc).base A.coordinate.u = algebraMap H.E H.A ⟨Complex.I,hi⟩ :=
  A.property.2.2.2.2.1

/-- The action and location use the same mark. -/
theorem calibration : Calibration p A.V A.f A.s A.J := A.property.2.2.2.2.2.1

/-- The projection carries every landing to the starting location. -/
theorem anchor (x : P.Y) (h : x ∈ P.landing) :
    (line H.E).H.loc A.s = (line H.E).H.loc (A.f.lift (p.mark x)) :=
  A.calibration.2.2.1 x h

/-- All even powers use exactly this pass. -/
theorem powers (a : ℕ) : Installed p A.f A.V A.s A.J a := A.property.2.2.2.2.2.2 a

end Actual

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
  exact ⟨⟨⟨V, ⟨f, L⟩, s, J⟩, spec, det, aligned, X, face,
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
