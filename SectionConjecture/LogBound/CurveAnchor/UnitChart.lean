import SectionConjecture.LogBound.CurveAnchor.Bridge
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData

/-!
# A two-coordinate chart for a Legendre factor at a boundary

Write the Legendre coordinate as the parameter times a unit.
To follow a marking through the punctured chart, it suffices to
interpolate those two functions. The face still records all the
original parameters.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Transport

variable (E : IntermediateField ℚ ℂ)

open MvPolynomial in
/-- The parameter t and the unit u, with tu avoiding ±1. -/
def chart : BoundaryPair E Unit where
  poly := X (some ()) * ((X none * X (some ())) ^ 2 - 1)
  ne := by
    intro h
    have := congrArg (aeval (R := E) (splice (fun _ : Unit => (1 : E)) 0)) h
    simp [splice] at this
  zero_ne := by simp [splice, X_ne_zero]

lemma good_chart (x : Option Unit → ℂ) :
    x ∈ (chart E).good ↔ x (some ()) ≠ 0 ∧ (x none * x (some ())) ^ 2 ≠ 1 := by
  change (chart E).eval x ≠ 0 ↔ _
  simp [chart, Plain.eval, sub_eq_zero]

variable [FiniteDimensional ℚ E]

/-- Product map to the punctured Legendre line. -/
def productMap : Hom (chart E).U (line E).H :=
  (line E).liftHom (chart E).U le_rfl
    (fun _ => (chart E).open.X none * (chart E).open.X (some ())) <| by
      apply (line E).defined_iff _ _ _ |>.mpr
      intro s
      obtain ⟨h, h0⟩ := ((chart E).good_open _).mp ((chart E).open.good_coord s)
      obtain ⟨hu, h1⟩ := (good_chart E _).mp h
      apply (good_iff E _).mpr
      simp only [Function.comp_apply, map_mul]
      exact ⟨mul_ne_zero h0 hu, h1⟩

lemma product_X :
    (productMap E).ψ ((line E).X ()) =
      (chart E).open.X none * (chart E).open.X (some ()) :=
  (line E).liftHom_X ..

variable {E} {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H}

/-- Ambient data for one factor, with the denominator already
absorbed into the unit. -/
structure Coordinate (e : Edge D.A U.A) (f : Pass U (line E).H) where
  c : E →+* e.A
  face (x : D.Pt) (r : E) : x (e.base (c r)) = algebraMap E ℂ r
  constants (r : E) : e.loc (c r) = f.ψ (algebraMap E (line E).A r)
  u : e.A
  unit : IsUnit u
  away : IsUnit ((e.t * u)^2 - 1)
  product : e.loc (e.t * u) = f.ψ ((line E).X ())

namespace Coordinate

variable (C : Coordinate e f)

/-- The map on the ambient rings. -/
def ambient : (chart E).A →+* e.A :=
  (chart E).lift C.c (splice (fun _ => C.u) e.t) (by
    simpa [chart, splice, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sub,
      MvPolynomial.eval₂_pow] using C.unit.mul C.away)

lemma ambient_X (i : Option Unit) :
    C.ambient ((chart E).X i) = splice (fun _ => C.u) e.t i :=
  (chart E).lift_X ..

lemma ambient_base (r : E) :
    C.ambient (algebraMap E (chart E).A r) = C.c r :=
  (chart E).lift_base ..

/-- The auxiliary edge has the original face. -/
def edge : Edge D.A (chart E).U.A where
  A := (chart E).A
  t := (chart E).X none
  base := e.base.comp C.ambient
  loc := (chart E).loc.ψ
  zero := by rw [RingHom.comp_apply, C.ambient_X]; exact e.zero
  smooth := (chart E).edge.smooth
  away := (chart E).loc_away
  conn := inferInstance

/-- The square preserves the full parameter. -/
def square : e.Square C.edge :=
  e.square (F := C.edge) C.ambient (RingHom.id _) 1
    ((C.ambient_X none).trans (pow_one e.t).symm) rfl

lemma loc_square (v : (chart E).A) :
    C.square.openMap ((chart E).loc.ψ v) = e.loc (C.ambient v) :=
  RingHom.congr_fun C.square.onOpen v

/-- Projection along the square gives the specified Legendre pass
on coordinate rings. -/
theorem projection : C.square.openMap.comp (productMap E).ψ = f.ψ := by
  apply (line E).ext_ring
  · intro r
    have a : (productMap E).ψ (algebraMap E (line E).A r) =
        algebraMap E (chart E).open.A r := (productMap E).comm r
    have b : (chart E).loc.ψ (algebraMap E (chart E).A r) =
        algebraMap E (chart E).open.A r := (chart E).loc.comm r
    rw [RingHom.comp_apply, a, ← b, C.loc_square, C.ambient_base, C.constants]
  rintro ⟨⟩
  rw [RingHom.comp_apply, product_X, ← (chart E).loc_X, ← (chart E).loc_X,
    ← map_mul, C.loc_square, map_mul C.ambient, C.ambient_X, C.ambient_X]
  exact C.product

/-- The equations with denominators cleared produce the chart.
The denominator can include a change of the transverse parameter. -/
theorem of_fraction (c : E →+* e.A)
    (face : ∀ (x : D.Pt) (r : E), x (e.base (c r)) = algebraMap E ℂ r)
    (constants : ∀ r : E, e.loc (c r) = f.ψ (algebraMap E (line E).A r))
    (k v : e.A) (hk : IsUnit k) (hv : IsUnit v) (hg : IsUnit ((e.t * k)^2 - v^2))
    (hx : f.ψ ((line E).X ()) * e.loc v = e.loc (e.t * k)) :
    ∃ C : Coordinate e f, C.u * v = k := by
  let u := k * ↑hv.unit⁻¹
  have h : u * v = k := by simp [u, mul_assoc, hv.val_inv_mul]
  have h' : e.t * u * v = e.t * k := by rw [mul_assoc, h]
  have good : IsUnit ((e.t * u)^2 - 1) := by
    have eq : ((e.t * u)^2 - 1) * v^2 = (e.t * k)^2 - v^2 := by
      rw [sub_mul, ← mul_pow, h', one_mul]
    exact isUnit_of_mul_isUnit_left (eq.symm ▸ hg)
  have prod : e.loc (e.t * u) = f.ψ ((line E).X ()) := by
    apply (hv.map e.loc).mul_left_inj.mp
    rw [← map_mul, h', hx]
  exact ⟨⟨c, face, constants, u, hk.mul (Units.isUnit _), good, prod⟩, h⟩

/-- Read the unit in the prescribed marking on a ray. -/
lemma eval_fraction {x : D.Pt} (a : MarkedRay U e x.toRingHom)
    {k v : e.A} (hv : IsUnit v) (h : C.u * v = k) (i) :
    a.ray.point i C.u = a.ray.point i k / a.ray.point i v := by
  rw [eq_div_iff (hv.map (a.ray.point i)).ne_zero, ← map_mul, h]

end Coordinate
end SectionConjecture.LogBound.CurveAnchor.Legendre
