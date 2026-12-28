import SectionConjecture.LogBound.PlaneAnchor.ChartValues
import SectionConjecture.LogBound.PlaneAnchor.EtaleEdgeChart
import SectionConjecture.LogBound.PlaneAnchor.EtaleCut

/-!
# Conjugate lifts on a single chart of the smoothing

Choose a pointed component once at the first mark. Its face is the
complex point, so the same component receives every conjugate. Lift a
sufficiently short initial segment there, retaining the endpoint over
the prescribed mark of the punctured family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport.EtaleEdgeChart

open AlgebraicGeometry CategoryTheory Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Smoothing
open scoped unitInterval Topology

private theorem push_map {V W : Scheme.{0}} (g : V ⟶ W)
    {x y : V.pt ℂ} {a b : W.pt ℂ} (e : g.pt x = a) (d : g.pt y = b)
    (p : Curves.Paths.ComplexEtalePath x y) :
    ((Arch.liftEquiv g a).symm ⟨x, e⟩).pushPath ((Arch.liftEquiv g b).symm ⟨y, d⟩) p =
      Curves.Paths.mapEtalePath g e d p := by
  subst a b
  exact OverPoint.Lift.pushPath_taut (f := g) p

variable {S J : Hall} {F : Edge S.A J.A} {B : Type} [CommRing B] {f : F.A →+* B}
    [Etale (Sp.map f)] {x y : S.Pt} {u : B →+* ℂ}
    (C : EtaleEdgeChart F f x.toRingHom u)

/-- Restrict through the same complex point of the face, including at conjugates. -/
def faceSquare : ChartSquare (.of (Sp.map f)) (Sp.map F.base) :=
  ⟨Sp ℂ, Sp.map C.square.face, Sp.map u, by rw [C.face]; exact C.face_fac⟩

/-- Restrict on the complement of the parameter divisor. -/
def starSquare : ChartSquare (.of (Sp.map f)) (Sp.map F.loc) :=
  ⟨Sp C.V, Sp.map C.square.openMap, C.punctured, C.punctured_fac⟩

variable (τ : ℂ →+* ℂ) (h : τ.comp x.toRingHom = y.toRingHom)

/-- The face lift at the conjugate mark. -/
def faceLift : (S.port y).Lift C.faceSquare.v :=
  (Arch.liftEquiv _ _).symm ⟨Sp.pt τ, seat C.square.face (C.conjugate τ h)⟩

theorem faceLift_fac : (C.faceLift τ h).hom ≫ C.faceSquare.w = Sp.map (τ.comp u) :=
  (Sp.map_comp τ u).symm

/-- Lifted ray, punctured endpoint and continuous chart lift on a single segment. -/
structure Lifted (a : MarkedRay J F y.toRingHom) where
  ray : Ray C.edge.A
  endpoint : C.V →+* ℂ
  runs : C.edge.Runs ray τ endpoint
  sends : C.square.Sends ray a.ray
  overPt : endpoint.comp C.square.openMap = J.eval (a.lift 1)
  lift : ∀ t, (Arch.toGeomPt (Sp.pt (a.ray.point t))).Lift (Sp.map f)
  cont : Continuous (fun t => (⟨(lift t).hom⟩ : (Sp B).pt ℂ))
  start : (lift 0).hom = Sp.map (τ.comp u)
  finish : Sp.map endpoint ≫ C.punctured = (lift 1).hom

omit [Etale (Sp.map f)] in
include h in
/-- The two marks can use independent cut lengths, after choosing the chart class. -/
theorem eventually_lifted (a : MarkedRay J F y.toRingHom) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
      Nonempty (C.Lifted τ (CurveAnchor.cut a r hr)) := by
  filter_upwards [etale_cut C.square C.strict (C.conjugate τ h) a] with r H
  intro hr
  obtain ⟨b, v, hb, hs, he, _, l, hl, heq⟩ := H hr
  obtain ⟨m, hm, i, j⟩ := C.chart_lift hb l hl heq
  exact ⟨⟨b, v, hb, hs, he, m, hm, i, j⟩⟩

namespace Lifted

variable {C τ} {a : MarkedRay J F y.toRingHom} (L : C.Lifted τ a)

/-- The endpoint upstairs as a lift over the original punctured point. -/
def starLift : (J.port (J.loc (a.lift 1))).Lift C.starSquare.v :=
  (Arch.liftEquiv _ _).symm ⟨Sp.pt L.endpoint, seat C.square.openMap L.overPt⟩

theorem starLift_fac : L.starLift.hom ≫ C.starSquare.w = (L.lift 1).hom :=
  L.finish

/-- Lift the face and punctured routes with the same conjugation.
These are the two path equalities of `square_of_cuts`. -/
theorem paths [Current] {b : MarkedRay J F x.toRingHom}
    (K : C.Lifted (RingHom.id ℂ) b) (h : τ.comp x.toRingHom = y.toRingHom) :
    (C.faceLift (RingHom.id ℂ) (y := x) rfl).pushPath (C.faceLift τ h) (via τ rfl) =
        via τ h ∧
      K.starLift.pushPath L.starLift (C.edge.up K.runs L.runs (via τ rfl)) =
        b.up a (via τ h) := by
  constructor
  · exact (push_map _ (seat _ (C.conjugate (RingHom.id ℂ) (y := x.toRingHom) rfl))
      (seat _ (C.conjugate τ h)) (via τ rfl)).trans (C.send_via τ h)
  · refine (push_map _ (seat _ K.overPt) (seat _ L.overPt)
      (C.edge.up K.runs L.runs (via τ rfl))).trans ?_
    rw [← C.send_via τ h]
    exact C.square.send_up K.runs L.runs b.runs a.runs C.face (C.conjugate τ h)
      K.overPt L.overPt K.sends L.sends (via τ rfl)

end Lifted

end SectionConjecture.LogBound.PlaneAnchor.Transport.EtaleEdgeChart
