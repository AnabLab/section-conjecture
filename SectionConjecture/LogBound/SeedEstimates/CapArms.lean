import SectionConjecture.LogBound.SeedEstimates.ArmBridge
import SectionConjecture.LogBound.SeedEstimates.CorrectedArm

/-!
# Read the affine arm on the prescribed radial path

Trmark 155–174 and 187–220. A square is fixed before moving the base
and taking the radial paths. Only the argument of the root, the
horizontal coordinates and the embedding of the coefficient field
have to be read on each path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ι : Type} [Finite ι]
    {B : BoundaryPair K ι} {d : ℕ+}

/-- A fixed square and its regular coefficients on the rooted chart. -/
structure Arm (E : Edge R W) (B : BoundaryPair K ι) (d : ℕ+) where
  base : B.face.A →+* E.A
  H : Option ι → E.A
  sq : UnitSquare E B.edge
  power : sq.e = d.val
  face : sq.face = E.base.comp base
  coords (i) : sq.ambient (B.X i) =
    splice (base ∘ B.face.X) (E.t ^ d.val) i + (E.t ^ d.val)^2 * H i

variable {x : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A}
    {O : VariationTuple} {φ : Move} {s τ : ℂ} (f : O.RayLift φ s τ)
    (A : ∀ j, Arm E (O.B j) d)

/-- The same coefficient function for the endpoint calculation and
the sweep estimate. -/
def onRay (A : ∀ j, Arm E (O.B j) d) (a : Ray E.A) : Correction O :=
  fun j t i => a.point t ((A j).H i)

variable (h : E.Runs a x u) (log : ∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.val)
    (punctured : ∀ t : I, t ≠ 0 → a.point t E.t ≠ 0)

include h log punctured in
theorem root_value (t : I) : a.point t E.t ^ d.val = (t : ℝ) * Puiseux.q τ := by
  by_cases ht : t = 0
  · subst t
    rw [h.start, RingHom.comp_apply, E.zero, map_zero, zero_pow d.pos.ne']
    simp
  have pos : 0 < (t : ℝ) := lt_of_le_of_ne t.prop.1 (fun e => ht (Subtype.ext e.symm))
  rw [← h.exp t (punctured t ht), log t (punctured t ht)]
  exact (Puiseux.q_div_pow _ d).trans (q_rayLog τ t pos)

include h log punctured in
/-- Read the same fixed squares for all legs, including the horizontal
face at the start of the path. -/
theorem along_arms
    (scalars : ∀ j c, a.point 0 ((A j).base
      (algebraMap (O.t j).E (O.B j).face.A c)) = algebraMap (O.t j).E ℂ c)
    (horizontal : ∀ j t i, a.point t ((A j).base ((O.B j).face.X i)) =
      (O.a j).line φ s t i) :
    AlongCap E f (onRay A a) (Puiseux.q τ) x a (fun j => (A j).sq) d where
  power j := (A j).power
  log := log
  face j := by
    rw [(A j).face, ← RingHom.comp_assoc, ← h.start]
    apply (O.B j).face.ext_ring
    · intro c
      exact (scalars j c).trans ((f j).x.commutes c).symm
    · intro i
      rw [RingHom.comp_apply, horizontal, ← (f j).via]
      simp [Arc.line, Arc.b, Plain.coord]
  coords j t i := by
    rw [(A j).coords, map_add, map_mul, map_pow, map_pow, root_value h log punctured t]
    have he : a.point t (splice ((A j).base ∘ (O.B j).face.X) (E.t ^ d.val) i) =
        splice ((O.a j).line φ s t) ((t : ℝ) * Puiseux.q τ) i := by
      cases i with
      | none => exact (map_pow ..).trans (root_value h log punctured t)
      | some i => exact horizontal j t i
    rw [he]
    simp only [point, onRay, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
