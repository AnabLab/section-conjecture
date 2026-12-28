import SectionConjecture.LogBound.SeedEstimates.CuspLine

/-!
# The prescribed rooted coordinate over the arithmetic base

Trmark 155–174. The same polynomial map gives the base specialization
at the face, the arc of the chosen order, and the arguments of the
formal series on the radial path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial
open scoped unitInterval

variable {J : Hall} (C : Cage J) (hc : C.cusp) (d : ℕ+)
    {A : Type} [CommRing A] (base : A →+* J.A)

/-- Base change with the actual root as the new transverse variable. -/
def rail : A[X] →+* (rooted C hc d).A :=
  eval₂RingHom ((passive C hc d).comp base) (rooted C hc d).t

theorem rail_X : rail C hc d base X = (rooted C hc d).t :=
  eval₂_X ..

theorem rail_C (a : A) : rail C hc d base (Polynomial.C a) = passive C hc d (base a) :=
  eval₂_C ..

variable {B : PuncturedLineData A} (line : B.B →+* C.W.A)
    (hb : ∀ a, line (algebraMap A B.B a) = algebraMap J.A C.B (base a))
    (hw : line B.w = C.w)

include hb in
theorem rail_base (a : A) :
    projection C hc d (line (algebraMap A B.B a)) =
      (rooted C hc d).loc (rail C hc d base (Polynomial.C a)) := by
  rw [hb, rail_C, projection_base]

include hw in
theorem rail_time {c : A} (cusp : base c = 0) :
    projection C hc d (line B.w) =
      (rooted C hc d).loc (rail C hc d base (Polynomial.C c + X ^ d.val)) := by
  rw [hw, projection_root, map_add, rail_C, cusp, map_zero, zero_add,
    map_pow (rail C hc d base), rail_X]

variable {β : I → J.A →+* ℂ} {τ : ℂ} (hβ : Continuous β) (clear : Clear C β τ)

theorem rail_face (x : J.A →+* ℂ) :
    (x.comp (rooted C hc d).base).comp ((rail C hc d base).comp Polynomial.C) =
      x.comp base := by
  ext a
  change x ((rooted C hc d).base (rail C hc d base (Polynomial.C a))) = x (base a)
  rw [rail_C]
  apply congrArg x
  have : Nonempty (J.A →+* ℂ) := ⟨x⟩
  have eq := RingHom.congr_fun ((edge C hc).drop d).onFace
    (algebraMap J.A (filled C hc).B (base a))
  exact eq.symm.trans ((filled C hc).retraction_base _)

theorem rail_path (t : I) :
    ((cap C hc d hβ clear).ray.point t).comp (rail C hc d base) =
    eval₂RingHom ((β t).comp base)
      ((cap C hc d hβ clear).ray.point t (rooted C hc d).t) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, rail_C, cap_base, coe_eval₂RingHom, eval₂_C]
    rfl
  · rw [RingHom.comp_apply, rail_X, coe_eval₂RingHom, eval₂_X]

theorem rail_end (a : A) :
    (cap C hc d hβ clear).u ((rooted C hc d).loc (rail C hc d base (Polynomial.C a))) =
      β 1 (base a) := by
  rw [rail_C, cap_end]

end SectionConjecture.LogBound.SeedEstimates.CuspLine
