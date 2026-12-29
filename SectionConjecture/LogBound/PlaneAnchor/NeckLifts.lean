import SectionConjecture.LogBound.PlaneAnchor.ReadingCylinder
import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops
import SectionConjecture.LogBound.PlaneAnchor.GraphChange

/-!
# The paths of a logarithmic reading on the marked cylinder

Take the angular profile of every forward crossing to be constantly one.
The integral for the slope is taken on the initial seam. Its positive
orientation agrees with the marked waist at every phase and latitude.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cylinder

open OAI.NumberTheory.Transcendence Betti
open SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
open scoped unitInterval

variable {S G : Type} {C : Chart S G} {F : Pencil S G} {y : S × G × ℂ}
    {u v L : ℂ} (m : C.Cylinder F y u v (neck u v L))

/-- Even if chosen separately, the two lifts on a fixed sheet coincide. -/
theorem same_lift (n : C.Cylinder F y u v (neck u v L)) : m.lift = n.lift :=
  ContinuousMap.ext fun t => Subtype.ext ((m.apply t).trans (n.apply t).symm)

/-- The forward edge of the graph path, also used in reverse on the tree. -/
def through : Path (m.lift (0, 1)) (m.lift (1, 1)) :=
  (Smoothing.Necks.crossing (.const I 1)).map m.lift.continuous

/-- The seam loop for the coefficient of logarithmic time. -/
def rimLoop : Path (m.lift (0, 1)) (m.lift (0, 1)) :=
  ((Path.refl (0 : I)).prod (positiveTurn 1)).map m.lift.continuous

theorem through_val (t : I) : (m.through t).val = C.xy (y, traverse u v L t) := by
  change m.map (t, 1) = _
  rw [m.apply, neck_rotated]
  simp

theorem rimLoop_val (t : I) :
    (m.rimLoop t).val = C.xy (y, traverse u (v * Complex.exp L) spin t) := by
  have phase : (positiveTurn 1 t : ℂ) = Complex.exp ((t : ℂ) * spin) := by
    change (↑((1 : Circle) * Circle.exp (2 * Real.pi * (t : ℝ))) : ℂ) = _
    rw [one_mul, Circle.coe_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, spin]
    congr 1
    ring
  have inv : Complex.exp ((1 - (t : ℂ)) * spin) = (positiveTurn 1 t : ℂ)⁻¹ := by
    rw [phase, sub_mul, one_mul, Complex.exp_sub, spin, Complex.exp_two_pi_mul_I, one_div]
  change m.map (0, positiveTurn 1 t) = _
  rw [m.apply, neck_rotated]
  simp [traverse, inv, ← phase]

variable {E T A : Type} [TopologicalSpace (Option E)] [TopologicalSpace T] [AddCommGroup A]
    {N : C(Option E × I × Circle, T)} (e : Option E) (k : C(F.fibre y, T))
    (hk : ∀ r, k (m.lift r) = N (e, r))

include hk in
/-- The graph crossing is literally the projected integral path. -/
theorem through_read (z : C(I, Circle)) (hz : ∀ t, z t = 1) (c : (cochain A T).E 1) :
    pathEval (m.through.map k.continuous) c =
      pathEval ((Smoothing.Necks.crossing z).map (Smoothing.Necks.collar N e).continuous) c := by
  apply DFunLike.congr_fun (pathEval_congr ?_) c
  intro t
  change k (m.lift (t, 1)) = N (e, t, z t)
  rw [hz, hk]

include hk in
/-- Slide the initial seam to the marked waist, without reversing the angle. -/
theorem rimLoop_read (t : I) (d : Circle) (a : cohom A T 1) :
    loopValue (m.rimLoop.map k.continuous) a =
      loopValue (latitude N e t (positiveTurn d)) a := by
  let w : C(Option E × Circle, T) := ⟨fun r => N (r.1, t, r.2), by fun_prop⟩
  rw [latitude_read (neck := N) t w (fun _ _ => rfl)]
  exact angular_reading (neck := N) e 0 t w (fun _ _ => rfl)
    (m.rimLoop.map k.continuous) 1 (fun r => hk (0, positiveTurn 1 r))
    (positiveTurn d) (fun _ => rfl) a

include hk in
/-- Form used when comparing a one-piece subdivision with the marked loop. -/
theorem rimLoop_cocycle (t : I) (d : Circle) {c : (cochain A T).E 1}
    (hc : (cochain A T).Cycle c) :
    pathEval (m.rimLoop.map k.continuous) c =
      pathEval (latitude N e t (positiveTurn d)) c := by
  have h := m.rimLoop_read (N := N) e k hk t d ((cochain A T).cl c)
  rwa [loopValue_cl _ hc, loopValue_cl _ hc] at h

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cylinder
