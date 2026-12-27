import SectionConjecture.LogBound.PlaneAnchor.StripMotion
import SectionConjecture.LogBound.PlaneAnchor.StripLog

/-!
# The multiplier chart on a neighbourhood of the whole face

A point consists of the full face coordinate, a multiplier near one and
the edge time. The plane time is their quotient. We retain the evaluations
on the ambient chart, including the time-zero points, and the projections
to the punctured chart at every nonzero time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

variable {D U J : Hall} {A : Type} [CommRing A]

/-- The region can be arbitrarily thin at infinity. Its only global
condition is that it contain the entire face at multiplier one. -/
structure StripChart (e : Edge D.A U.A) (δ : e.A)
    (c : J.Pt → A →+* ℂ) (g : A →+* e.A) (eval : D.Pt → ℂ → A →+* ℂ) where
  region : Set ((D.Pt × ℂ) × ℂ)
  opened : IsOpen region
  face : ∀ x, ((x, 1), 0) ∈ region
  unit : ∀ q ∈ region, q.1.2 ≠ 0
  slit : ∀ q ∈ region, q.1.2⁻¹ ∈ Complex.slitPlane
  ambient : (D.Pt × ℂ) × ℂ → (e.A →+* ℂ)
  cont : ContinuousOn ambient region
  time : ∀ q ∈ region, ambient q e.t = q.2
  base : ∀ x : D.Pt, ambient ((x, 1), 0) = x.toRingHom.comp e.base
  coord : ∀ q ∈ region, (ambient q).comp g = eval q.1.1 (q.2 / q.1.2)
  eq : ∀ q ∈ region, ∀ v : e.A →+* ℂ, v δ = q.1.2 → v e.t = q.2 →
    v.comp g = eval q.1.1 (q.2 / q.1.2) → ambient q = v
  puncture : D.Pt × ℂ → J.Pt
  smooth : ContinuousOn (fun q => puncture (q.1.1, q.2 / q.1.2))
    {q : (D.Pt × ℂ) × ℂ | q ∈ region ∧ q.2 ≠ 0}
  reads : ∀ q ∈ region, q.2 ≠ 0 →
    c (puncture (q.1.1, q.2 / q.1.2)) = eval q.1.1 (q.2 / q.1.2)

variable {e : Edge D.A U.A} {δ : e.A} {c : J.Pt → A →+* ℂ} {g : A →+* e.A}
    {eval : D.Pt → ℂ → A →+* ℂ} {s t : D.Pt}

/-- The projected coordinates along one ray. The map to the full face
retains the free plane coefficients as well as the original base. -/
structure FaceRay (e : Edge D.A U.A) (δ : e.A) (g : A →+* e.A)
    (eval : D.Pt → ℂ → A →+* ℂ) (a : MarkedRay U e s.toRingHom) where
  d : C(I, D.Pt)
  start : d 0 = s
  coord : ∀ i, (a.ray.point i).comp g =
    eval (d i) (a.ray.point i e.t / a.ray.point i δ)

variable {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    (C : StripChart e δ c g eval)

/-- The full coordinates recover the original point of the ray. -/
theorem StripChart.on_ray (x : FaceRay e δ g eval a) (i : I)
    (h : ((x.d i, a.ray.point i δ), a.ray.point i e.t) ∈ C.region) :
    C.ambient ((x.d i, a.ray.point i δ), a.ray.point i e.t) = a.ray.point i :=
  C.eq _ h _ rfl rfl (x.coord i)

/-- A lifted path of coordinates with one common height for every
position and every angle of a full turn. -/
structure Band (C : StripChart e δ c g eval)
    (x : FaceRay e δ g eval a) (y : FaceRay e δ g eval b) (p : Path s t) where
  u : C(I × I, D.Pt × ℂ)
  bottom : ∀ i, u (i, 0) = (p i, 1)
  left : ∀ r, u (0, r) = (x.d r, a.ray.point r δ)
  right : ∀ r, u (1, r) = (y.d r, b.ray.point r δ)
  cont : Continuous (stripTime a.ray.z b.ray.z)
  ε : I
  pos : 0 < ε
  inside : ∀ v : I × I, v.2 < ε → ∀ r : I,
    (u v, stripTime a.ray.z b.ray.z v * Puiseux.q (r : ℝ)) ∈ C.region

end SectionConjecture.LogBound.PlaneAnchor.Transport
