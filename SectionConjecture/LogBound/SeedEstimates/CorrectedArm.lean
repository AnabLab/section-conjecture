import SectionConjecture.LogBound.SeedEstimates.IssuedReturn
import SectionConjecture.LogBound.SeedEstimates.SweepRays
import SectionConjecture.LogBound.SeedEstimates.EndpointMark
import SectionConjecture.LogBound.SeedEstimates.UnitSquare

/-!
# Project the rooted cap to a corrected arm of a generating line

Trmark 155–174 and 187–220. The logarithm on the cap is the radial
logarithm divided by the order of the root. On each leg recover the
principal logarithm of the vertical multiplier, including at zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A}
    {O : VariationTuple} {φ : Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {z : ℂ} {r : ℝ}
    (p : End f H z) (j : O.J) (d : UnitSquare E (O.B j).edge)
    (h : E.Runs a x u)

include h in
/-- It suffices to identify the actual affine coordinates along the
radial family. The full point comparison is then forced. -/
theorem End.project (face : x.comp d.face = (f j).x.toRingHom)
    (coords : ∀ t i, a.point t (d.ambient ((O.B j).X i)) = point f H z j t i) (t : I) :
    (a.point t).comp d.ambient = (p.ray j).point t := by
  refine p.point_eq j (g := fun t => (a.point t).comp d.ambient)
    ((compC d.ambient).continuous.comp h.cont) ?_ coords t
  rw [h.start, RingHom.comp_assoc, ← d.onFace, ← RingHom.comp_assoc, face, (p.runs j).start]

variable (clear : Clear f H r) (hz : ‖z‖ ≤ r)
    (face : x.comp d.face = (f j).x.toRingHom)
    (coords : ∀ t i, a.point t (d.ambient ((O.B j).X i)) = point f H z j t i)
    (log : ∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.e)

include h face coords p in
private theorem arm_power (t : I) :
    a.point t E.t ^ d.e * a.point t d.U =
      (t : ℝ) * Puiseux.q τ * (1 + (t : ℝ)*z*H j t none) := by
  rw [← map_pow, ← map_mul, ← d.power]
  change ((a.point t).comp d.ambient) ((O.B j).X none) = _
  rw [p.project j d h face coords, p.point_X]
  simp only [point, Pi.add_apply, splice, Pi.smul_apply, smul_eq_mul]
  ring

include clear hz h face coords log p in
private theorem arm_unit (t : I) :
    a.point t d.U = 1 + (t : ℝ)*z*H j t none := by
  by_cases ht : t = 0
  · subst t
    rw [h.start, RingHom.comp_apply, d.one]
    simp
  have pos : 0 < (t : ℝ) := lt_of_le_of_ne t.prop.1 (fun e => ht (Subtype.ext e.symm))
  have nz : ((t : ℝ) : ℂ) * Puiseux.q τ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast pos.ne') (Puiseux.q_ne _)
  have prod := arm_power p j d h face coords t
  have good : a.point t E.t ≠ 0 := by
    intro zero
    rw [zero, zero_pow d.pos.ne', zero_mul] at prod
    exact mul_ne_zero nz (Complex.slitPlane_ne_zero (clear.slit hz j t)) prod.symm
  have val : a.point t E.t ^ d.e = (t : ℝ) * Puiseux.q τ := by
    rw [← h.exp t good, log t good]
    exact (Puiseux.q_div_pow _ ⟨d.e,d.pos⟩).trans (q_rayLog τ t pos)
  rw [val] at prod
  exact mul_left_cancel₀ nz prod

include clear hz h face coords log in
/-- Both the value and argument of the multiplier are forced on
the actual radial path. The logarithm extends continuously by zero. -/
theorem End.sends : d.Sends a (p.ray j) := by
  have hc : Continuous (fun t : I => 1 + (t : ℝ)*z*H j t none) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const |>.mul ((continuous_apply none).comp (clear.cont j)))
  let l : C(I, ℂ) := ⟨fun t => Complex.log (1 + (t : ℝ)*z*H j t none) / (2 * π * Complex.I),
    (hc.clog (clear.slit hz j)).div_const _⟩
  refine ⟨p.project j d h face coords, l, ?_, ?_, ?_⟩
  · simp [l]
  · intro t
    have ne : (2 * π * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [arm_unit p j d h clear hz face coords log, Puiseux.q]
    exact (congrArg Complex.exp (mul_div_cancel₀ _ ne)).trans
      (Complex.exp_log (Complex.slitPlane_ne_zero (clear.slit hz j t)))
  · intro t ht
    rw [p.root, log t ht, div_mul_cancel₀ _ (by exact_mod_cast d.pos.ne' : (d.e : ℂ) ≠ 0)]
    rfl

/-- One root and one source ray for all legs of the presentation. -/
structure AlongCap (E : Edge R W) (f : O.RayLift φ s τ)
    (H : Correction O) (z : ℂ) (x : R →+* ℂ) (a : Ray E.A)
    (sq : ∀ j, UnitSquare E (O.B j).edge) (order : ℕ+) : Prop where
  power (k : O.J) : (sq k).e = order.val
  log (t) : a.point t E.t ≠ 0 → a.z t = rayLog τ t / order.val
  face (k : O.J) : x.comp (sq k).face = (f k).x.toRingHom
  coords (k : O.J) (t i) :
    a.point t ((sq k).ambient ((O.B k).X i)) = point f H z k t i

variable {sq : ∀ j, UnitSquare E (O.B j).edge} {order : ℕ+}

include h in
theorem AlongCap.finish (cap : AlongCap E f H z x a sq order) (j : O.J) :
    u.comp (sq j).openMap = O.loc p.mark j := by
  apply (O.B j).edge.loc_ext
  rw [RingHom.comp_assoc, (sq j).onOpen, ← RingHom.comp_assoc, ← h.finish,
    p.project j (sq j) h (cap.face j) (cap.coords j), (p.runs j).finish]

include h clear hz in
theorem AlongCap.sends (cap : AlongCap E f H z x a sq order) (j : O.J) :
    (sq j).Sends a (p.ray j) :=
  p.sends j (sq j) h clear hz (cap.face j) (cap.coords j)
    (by rw [cap.power]; exact cap.log)

variable {x₀ : R →+* ℂ} {u₀ : W →+* ℂ} {a₀ : Ray E.A}
    {s₀ τ₀ : ℂ} {H₀ : Correction O} {z₀ : ℂ} {r₀ : ℝ}
    {f₀ : O.RayLift (RingHom.id ℂ) s₀ τ₀}
    (p₀ : End f₀ H₀ z₀)

/-- Use the corrected reference rays in all projections. Only the
comparison with the original home uses the prefix. -/
def End.origin : Origin O where
  mark := p₀.mark
  ray := p₀.ray
  runs j := by
    have e : (O.a j).base.toRingHom = (f₀ j).x.toRingHom := (f₀ j).via
    rw [e]
    exact p₀.runs j

include h clear hz in
theorem AlongCap.send [Current] (h₀ : E.Runs a₀ x₀ u₀)
    (clear₀ : Clear f₀ H₀ r₀) (hz₀ : ‖z₀‖ ≤ r₀)
    (cap₀ : AlongCap E f₀ H₀ z₀ x₀ a₀ sq order)
    (cap : AlongCap E f H z x a sq order) (base : φ.comp x₀ = x) (j : O.J) :
    Tangent.send (sq j).openMap (cap₀.finish p₀ h₀ j) (cap.finish p h j)
      (E.up h₀ h (via φ base)) =
      (O.B j).edge.up (p₀.origin.runs j) (p.runs j) (via φ (f j).via) := by
  have i : x₀.comp (sq j).face = (O.a j).base.toRingHom :=
    (cap₀.face j).trans (f₀ j).via.symm
  have ht : (O.B j).edge.t ≠ 0 := by
    intro zero
    have ne := ((O.B j).edge.loc_unit.map (O.loc p.mark j)).ne_zero
    exact ne (by rw [zero, map_zero, map_zero])
  refine ((sq j).send_up ht h₀ h (p₀.origin.runs j) (p.runs j) i (cap.face j)
    (cap₀.finish p₀ h₀ j) (cap.finish p h j) (cap₀.sends p₀ h₀ clear₀ hz₀ j)
      (cap.sends p h clear hz j) (via φ base)).trans ?_
  rw [send_via]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
