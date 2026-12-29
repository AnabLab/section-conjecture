import OAI.AlgebraicGeometry.ZilberPink.Tangent.RootDiagram
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic

/-!
# The tangential edge of the ordered punctured line

For the paired detector in trmark 155–220, keep the given ring away
from the cusp. Filling the zero section gives the ambient space. Taking
a root of the transverse parameter leaves every passive coordinate alone.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial
open scoped Classical unitInterval

variable {J : Hall} (C : Cage J)

/-- Put the cusp back, with zero as the new section. -/
def filled (hc : C.cusp) : Cage J where
  holes := C.holes.erase 0
  aux := 0
  sep i hi j hj := C.sep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
  clear i hi := C.sep 0 hc i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm

variable (hc : C.cusp)

theorem divisor : C.divisor = (filled C hc).divisor * X := by
  have eq := Finset.prod_erase_mul _ (fun i => (X - Polynomial.C i : J.A[X])) hc
  rw [map_zero, sub_zero] at eq
  exact eq.symm

def puncture : (filled C hc).B →+* C.B :=
  (filled C hc).ptHom (algebraMap J.A C.B) C.w
    (fun i hi => C.w_clear i (Finset.mem_of_mem_erase hi))

theorem puncture_base (a : J.A) :
    puncture C hc (algebraMap J.A (filled C hc).B a) = algebraMap J.A C.B a :=
  (filled C hc).ptHom_base ..

theorem puncture_w : puncture C hc (filled C hc).w = C.w :=
  (filled C hc).ptHom_w ..

private theorem away :
    letI := (puncture C hc).toAlgebra
    IsLocalization.Away (filled C hc).w C.B := by
  let := (puncture C hc).toAlgebra
  have : IsLocalization.Away ((filled C hc).divisor * X) C.B := by
    rw [← divisor C hc]
    infer_instance
  have : IsScalarTower J.A[X] (filled C hc).B C.B := by
    apply IsScalarTower.of_algebraMap_eq'
    symm
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact puncture_base C hc a
    · exact puncture_w C hc
  exact BoundaryPair.away_aux (filled C hc).B C.B (filled C hc).divisor X

attribute [local instance] Polynomial.algebra in
private theorem smooth (D : Cage J) :
    (eval₂RingHom (algebraMap ℚ D.B) D.w).Smooth := by
  have : Algebra.FormallyEtale ℚ J.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ J.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ J.E := .mk
  have h := RingHom.Smooth.isStableUnderBaseChange ℚ J.A ℚ[X] J.A[X]
    (RingHom.smooth_algebraMap.mpr (.comp ℚ J.E J.A))
  have s : (algebraMap J.A[X] D.B).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  suffices eval₂RingHom (algebraMap ℚ D.B) D.w =
      (algebraMap J.A[X] D.B).comp (algebraMap ℚ[X] J.A[X]) by
    rw [this]
    exact h.comp s
  apply ringHom_ext' (Subsingleton.elim ..)
  rw [coe_eval₂RingHom, eval₂_X]
  change D.w = algebraMap J.A[X] D.B (X.map (algebraMap ℚ J.A))
  rw [map_X]
  rfl

/-- The ordered Hall and the issued punctured ring themselves. -/
abbrev edge : Edge J.A C.W.A where
  A := (filled C hc).B
  t := (filled C hc).w
  base := (filled C hc).retraction
  loc := puncture C hc
  smooth := smooth _
  zero := (filled C hc).retraction_w
  away := away C hc
  conn := inferInstance

local instance : Nonempty (J.A →+* ℂ) := ⟨J.a.toRingHom⟩

variable (d : ℕ+)

/-- Take the prescribed root on the same ordered cage. -/
abbrev rooted := (edge C hc).hub d

abbrev passive : J.A →+* (rooted C hc d).A :=
  (Root.base _ d).comp (algebraMap J.A (filled C hc).B)

abbrev projection : C.W.A →+* (edge C hc).Deck d :=
  ((edge C hc).drop d).openMap

theorem projection_base (x : J.A) :
    projection C hc d (algebraMap J.A C.B x) = (rooted C hc d).loc (passive C hc d x) := by
  rw [← puncture_base C hc x]
  exact RingHom.congr_fun ((edge C hc).drop d).onOpen (algebraMap J.A (filled C hc).B x)

theorem projection_root :
    projection C hc d C.w = (rooted C hc d).loc ((rooted C hc d).t ^ d.val) := by
  have h := RingHom.congr_fun ((edge C hc).drop d).onOpen (edge C hc).t
  rw [RingHom.comp_apply, RingHom.comp_apply, ((edge C hc).drop d).power] at h
  rw [← puncture_w C hc]
  exact h

/-- The radius test only concerns the remaining holes. The crossing at
the zero section is allowed. -/
def Clear (β : I → J.A →+* ℂ) (τ : ℂ) : Prop :=
  ∀ t : I, ∀ i ∈ C.holes, i ≠ 0 → (t : ℝ) * Puiseux.q τ ≠ β t i

variable {β : I → J.A →+* ℂ} {τ : ℂ}
    (hβ : Continuous β) (clear : Clear C β τ)
include clear in
private theorem valid (t : I) :
    ∀ i ∈ (filled C hc).holes, IsUnit ((t : ℝ) * Puiseux.q τ - β t i) :=
  fun i hi => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (clear t i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)))

/-- The radial family before taking roots. -/
def radial (clear : Clear C β τ) : Ray (edge C hc).A where
  point t := (filled C hc).ptHom (β t) ((t : ℝ) * Puiseux.q τ) (valid C hc clear t)
  z := rayLog τ

theorem radial_base (t : I) (a : J.A) :
    (radial C hc clear).point t (algebraMap J.A (filled C hc).B a) = β t a :=
  (filled C hc).ptHom_base (β t) _ (valid C hc clear t) a

theorem radial_time (t : I) :
    (radial C hc clear).point t (edge C hc).t = (t : ℝ) * Puiseux.q τ :=
  (filled C hc).ptHom_w (β t) _ (valid C hc clear t)

theorem radial_ne (t : I) (ht : t ≠ 0) :
    (radial C hc clear).point t (edge C hc).t ≠ 0 := by
  rw [radial_time]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by simpa using ht)) (Complex.exp_ne_zero _)

include hβ in
private theorem runs :
    (edge C hc).Runs (radial C hc clear) (β 0)
      ((edge C hc).unlock ((radial C hc clear).point 1)
        (isUnit_iff_ne_zero.mpr (radial_ne C hc clear 1 one_ne_zero))) where
  start := by
    apply (filled C hc).hom_ext
    · intro a
      rw [radial_base, RingHom.comp_apply]
      change β 0 a = β 0 ((filled C hc).retraction _)
      rw [PuncturedLineData.retraction_base]
    · change _ = β 0 ((edge C hc).base (edge C hc).t)
      rw [Edge.zero, map_zero]
      change (radial C hc clear).point 0 (edge C hc).t = _
      rw [radial_time]
      simp
  finish := ((edge C hc).unlock_comp _ _).symm
  cont := by
    apply continuous_points.mpr
    apply (filled C hc).continuous_family
    · intro a
      exact (continuous_points.mp hβ a).congr (fun t => (radial_base C hc clear t a).symm)
    · have ht : Continuous (fun t : I => (t : ℝ) * Puiseux.q τ) := by fun_prop
      exact ht.congr (fun t => (radial_time C hc clear t).symm)
  arg := by
    refine continuousOn_const.add (ContinuousOn.div_const (Complex.continuous_ofReal.comp_continuousOn
      (f := fun t : I => Real.log t) ?_) _)
    apply continuous_subtype_val.continuousOn.log
    intro t ht hz
    apply ht
    rw [radial_time, hz, Complex.ofReal_zero, zero_mul]
  exp t ht := by
    rw [radial_time] at ht ⊢
    exact q_rayLog τ t (lt_of_le_of_ne t.property.1 (by
      intro he
      exact ht (by rw [← he, Complex.ofReal_zero, zero_mul])))

/-- A single radius and horizontal path give the exact rooted ray and
the endpoint of the original ring map, including all winding. -/
def cap (hβ : Continuous β) (clear : Clear C β τ) : (rooted C hc d).RootDiagram :=
  Edge.RootDiagram.load d
    (show (edge C hc).RootDiagram from ⟨β 0, _, radial C hc clear, runs C hc hβ clear⟩)

theorem cap_base (t : I) (a : J.A) :
    (cap C hc d hβ clear).ray.point t (passive C hc d a) = β t a := by
  let c : (edge C hc).RootDiagram := ⟨β 0, _, radial C hc clear, runs C hc hβ clear⟩
  exact (RingHom.congr_fun (c.cap_base d t) (algebraMap J.A (filled C hc).B a)).trans
    (radial_base C hc clear t a)

theorem cap_log (t : I) : (cap C hc d hβ clear).ray.z t = rayLog τ t / (d.val : ℂ) := rfl

theorem cap_ne (t : I) (ht : t ≠ 0) : (cap C hc d hβ clear).ray.point t (rooted C hc d).t ≠ 0 := by
  let c : (edge C hc).RootDiagram := ⟨β 0, _, radial C hc clear, runs C hc hβ clear⟩
  exact (c.cap_zero d t).not.mpr (radial_ne C hc clear t ht)

theorem cap_start : (cap C hc d hβ clear).x = β 0 := rfl

theorem cap_last : (cap C hc d hβ clear).ray.z 1 = τ / (d.val : ℂ) := by
  simp [cap_log, rayLog]

theorem cap_end (a : J.A) :
    (cap C hc d hβ clear).u ((rooted C hc d).loc (passive C hc d a)) = β 1 a := by
  rw [← RingHom.comp_apply, ← (cap C hc d hβ clear).runs.finish]
  exact cap_base C hc d hβ clear 1 a

theorem cap_projected :
    (cap C hc d hβ clear).u (projection C hc d C.w) = Puiseux.q τ := by
  rw [← puncture_w C hc]
  have h := RingHom.congr_fun ((edge C hc).drop d).onOpen (edge C hc).t
  let c : (edge C hc).RootDiagram := ⟨β 0, _, radial C hc clear, runs C hc hβ clear⟩
  change (cap C hc d hβ clear).u (((edge C hc).drop d).openMap.comp
    (edge C hc).loc ((edge C hc).t)) = _
  rw [h, RingHom.comp_apply, ← RingHom.comp_apply, ← (cap C hc d hβ clear).runs.finish]
  refine (RingHom.congr_fun (c.cap_base d 1) (edge C hc).t).trans ?_
  change (radial C hc clear).point 1 (edge C hc).t = _
  rw [radial_time]
  simp

end SectionConjecture.LogBound.SeedEstimates.CuspLine
