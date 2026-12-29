import SectionConjecture.LogBound.CurveAnchor.Paired

/-!
# The two Legendre coordinates on a rescaled edge

The parameter of an edge is allowed to differ from the coordinate
w by a unit restricting to one. Divide both Legendre multipliers
by that unit, and the second one also by the Möbius denominator.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Coefficients LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f g : Pass U (line E).H}

/-- An equation in the ambient ring gives a unit coordinate after
rescaling the parameter. Only the numerator remains on the face. -/
theorem coordinate_of_scaled (c : E →+* e.A)
    (face : ∀ (x : D.Pt) (r : E), x (e.base (c r)) = algebraMap E ℂ r)
    (constants : ∀ r : E, e.loc (c r) = f.ψ (algebraMap E (line E).A r))
    (w k d δ : e.A) (hk : IsUnit k) (hd : IsUnit d) (hd0 : e.base d = 1)
    (hδ : IsUnit δ) (hδ0 : e.base δ = 1) (ht : e.t = w * δ)
    (good : IsUnit ((k * w)^2 - d^2))
    (hx : f.ψ ((line E).X ()) * e.loc d = e.loc (k * w)) :
    ∃ C : Coordinate e f, e.base C.u = e.base k := by
  have hg : IsUnit ((e.t * k)^2 - (d * δ)^2) := by
    rw [ht, show (w * δ * k)^2 - (d * δ)^2 = ((k * w)^2 - d^2) * δ^2 by ring]
    exact good.mul (hδ.pow 2)
  have eq : f.ψ ((line E).X ()) * e.loc (d * δ) = e.loc (e.t * k) := by
    rw [map_mul, ← mul_assoc, hx, ← map_mul, ht, mul_comm k w, mul_right_comm]
  obtain ⟨C,h⟩ := Coordinate.of_fraction c face constants k (d * δ) hk (hd.mul hδ) hg eq
  exact ⟨C, C.unit_face (by rw [map_mul,hd0,hδ0,one_mul]) h⟩

/-- Read the ratio on the face from both Legendre equations. -/
theorem coordinate_pair (c : E →+* e.A)
    (face : ∀ (x : D.Pt) (r : E), x (e.base (c r)) = algebraMap E ℂ r)
    (first : ∀ r : E, e.loc (c r) = f.ψ (algebraMap E (line E).A r))
    (second : ∀ r : E, e.loc (c r) = g.ψ (algebraMap E (line E).A r))
    (w k y δ : e.A) (hk : IsUnit k) (hy : IsUnit y)
    (hδ : IsUnit δ) (hδ0 : e.base δ = 1) (ht : e.t = w * δ)
    (hd : IsUnit (1 + (y - 1) * w)) (h₁ : IsUnit ((k * w)^2 - 1))
    (h₂ : IsUnit ((k * w * y)^2 - (1 + (y - 1) * w)^2))
    (hx : f.ψ ((line E).X ()) = e.loc (k * w))
    (hz : g.ψ ((line E).X ()) * e.loc (1 + (y - 1) * w) = e.loc (k * w * y)) :
    ∃ (C : Coordinate e f) (C' : Coordinate e g), e.base C'.u = e.base C.u * e.base y := by
  have hw := e.zero
  rw [ht, map_mul, hδ0, mul_one] at hw
  have hd0 : e.base (1 + (y - 1) * w) = 1 := by
    rw [map_add, map_one, map_mul, hw, mul_zero, add_zero]
  obtain ⟨C,h⟩ := coordinate_of_scaled c face first w k 1 δ hk isUnit_one (map_one _)
    hδ hδ0 ht (by rwa [one_pow]) (by rwa [map_one, mul_one])
  obtain ⟨C',h'⟩ := coordinate_of_scaled c face second w (k * y) _ δ (hk.mul hy) hd hd0
    hδ hδ0 ht (by rwa [mul_right_comm k y]) (by rwa [mul_right_comm k y])
  exact ⟨C,C', by rw [h', map_mul, h]⟩

end SectionConjecture.LogBound.CurveAnchor.Legendre
