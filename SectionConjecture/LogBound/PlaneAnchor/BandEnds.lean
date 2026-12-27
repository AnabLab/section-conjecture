import SectionConjecture.LogBound.PlaneAnchor.BandCoordinates
import SectionConjecture.LogBound.CurveAnchor.Tail

/-!
# The two ends of a band in plane and Legendre coordinates

The reciprocal multiplier gives exactly the same logarithm in both
expansions, including the branch determined by the marked ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Coefficients LegendreFamily
open scoped unitInterval

variable {D U J : Hall} {A : Type} [CommRing A]
    {e : Edge D.A U.A} {δ : e.A} {c : J.Pt → A →+* ℂ} {g : A →+* e.A}
    {eval : D.Pt → ℂ → A →+* ℂ} {s t : D.Pt}
    {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    {C : StripChart e δ c g eval} {x : FaceRay e δ g eval a} {y : FaceRay e δ g eval b}
    {p : Path s t} (B : Band C x y p)

/-- Projected point on the plane, with the original transverse time. -/
def FaceRay.point (x : FaceRay e δ g eval a) (i : I) : D.Pt × ℂ :=
  (x.d i, a.ray.point i e.t / a.ray.point i δ)

/-- The left cut recovers the projection of the first ray. -/
theorem Band.plane_left (i : I) : B.plane ((0, i), 0) = x.point i := by
  simp [Band.plane, turnTime, B.left, (strip_ends a b i).1, FaceRay.point,
    show Puiseux.q 0 = 1 by simp [Puiseux.q]]

/-- The right cut recovers the projection of the second ray. -/
theorem Band.plane_right (i : I) : B.plane ((1, i), 0) = y.point i := by
  simp [Band.plane, turnTime, B.right, (strip_ends a b i).2, FaceRay.point,
    show Puiseux.q 0 = 1 by simp [Puiseux.q]]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {gL : Pass U (line E).H} (L : Legendre.Coordinate e gL)

/-- The reciprocal coordinate also restricts to one along the face. -/
theorem reciprocal_base (hu : L.u * δ = 1) (hδ : e.base δ = 1) : e.base L.u = 1 := by
  simpa only [map_mul, hδ, mul_one, map_one] using congrArg e.base hu

/-- The two corrected logarithms agree with the Legendre logarithms at all heights. -/
theorem Band.log_ends (hu : L.u * δ = 1) (i : I) :
    B.log ((0, i), 0) = L.Z a 0 i ∧ B.log ((1, i), 0) = L.Z b 0 i := by
  have inv (v : e.A →+* ℂ) : (v δ)⁻¹ = v L.u :=
    inv_eq_of_mul_eq_one_left (by rw [← map_mul, hu, map_one])
  have h := turnLog_ends (δ := fun v => (B.u v).2) (j := i) a b δ
    (congrArg Prod.snd (B.left i)) (congrArg Prod.snd (B.right i))
  simp only [inv] at h
  exact h

end SectionConjecture.LogBound.PlaneAnchor.Transport
