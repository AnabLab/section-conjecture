import SectionConjecture.LogBound.SeedEstimates.CuspLine
import SectionConjecture.LogBound.SeedEstimates.RayPositive
import SectionConjecture.LogBound.SeedEstimates.LogCoordinate

/-!
# Identify a prescribed stationary ray on the rooted line

Trmark 194–212. The full logarithm and the constant passive coordinates
recover the actual stationary ray, including its open endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped Classical unitInterval

variable {J : Hall} (C : Cage J) (hc : C.cusp) (d : ℕ+)


private theorem point_ext {f g : (rooted C hc d).A →+* ℂ}
    (hp : ∀ a, f (passive C hc d a) = g (passive C hc d a))
    (ht : f (rooted C hc d).t = g (rooted C hc d).t) : f = g := by
  apply Root.ext
  · refine RingHom.congr_fun (show f.comp (Root.base (edge C hc).t d) =
        g.comp (Root.base (edge C hc).t d) from ?_)
    apply (filled C hc).hom_ext
    · exact hp
    · change f (Root.base (edge C hc).t d (edge C hc).t) =
        g (Root.base (edge C hc).t d (edge C hc).t)
      rw [← Root.pow, map_pow, map_pow]
      exact congrArg (· ^ d.val) ht
  · exact ht

variable {x : J.A →+* ℂ} {u : (edge C hc).Deck d →+* ℂ} {a : Ray (rooted C hc d).A}
    (h : (rooted C hc d).Runs a x u) {τ : ℂ}
    (steady : ∀ t b, a.point t (passive C hc d b) = x b)
    (log : ∀ t, a.z t = rayLog τ t / (d.val : ℂ))

include h log in
private theorem nonzero (t : I) (ht : t ≠ 0) : a.point t (rooted C hc d).t ≠ 0 := by
  refine ray_nonzero h ?_ t ht
  rw [funext log]
  refine (continuousOn_const.add (ContinuousOn.div_const (Complex.continuous_ofReal.comp_continuousOn
    (f := fun i : I => Real.log i) ?_) _)).div_const _
  apply continuous_subtype_val.continuousOn.log
  exact fun i hi e => hi (Subtype.ext e)

include h log steady in
theorem stationary_clear : Clear C (fun _ => x) τ := by
  intro t i hi ne
  have coord : a.point t (Root.base (edge C hc).t d (edge C hc).t) =
      (t : ℝ) * Puiseux.q τ := by
    rw [← Root.pow, map_pow]
    change a.point t (rooted C hc d).t ^ d.val = _
    by_cases ht : t = 0
    · subst t
      rw [h.start, RingHom.comp_apply, Edge.zero, map_zero, zero_pow d.pos.ne']
      simp
    · rw [← h.exp _ (nonzero C hc d h log t ht), log, Puiseux.q_div_pow]
      exact q_rayLog τ t (lt_of_le_of_ne t.property.1 fun e => ht (Subtype.ext e.symm))
  have unit := ((filled C hc).w_clear i (Finset.mem_erase.mpr ⟨ne, hi⟩)).map
    ((a.point t).comp (Root.base (edge C hc).t d))
  rw [map_sub] at unit
  rw [← coord, ← steady t i]
  exact sub_ne_zero.mp unit.ne_zero

include h log steady in
theorem stationary_eq (cl : Clear C (fun _ => x) τ) :
    let c := cap C hc d continuous_const cl
    a = c.ray ∧ u = c.u := by
  let c := cap C hc d continuous_const cl
  have ray : a = c.ray := by
    apply Ray.ext
    · funext t
      apply point_ext C hc d
      · exact fun b => (steady t b).trans (cap_base C hc d continuous_const cl t b).symm
      · exact same_coordinate h c.runs log (cap_ne C hc d continuous_const cl) t
    · exact funext log
  refine ⟨ray, (rooted C hc d).loc_ext ?_⟩
  exact h.finish.symm.trans ((congrArg (fun b : Ray (rooted C hc d).A => b.point 1) ray).trans c.runs.finish)

include h log steady in
theorem stationary_eq_at {y : J.A →+* ℂ} {z : ℂ}
    (ey : y = x) (ez : z = τ) (cl : Clear C (fun _ => y) z) :
    let c := cap C hc d continuous_const cl
    a = c.ray ∧ u = c.u := by
  subst y z
  exact stationary_eq C hc d h steady log cl

end SectionConjecture.LogBound.SeedEstimates.CuspLine
