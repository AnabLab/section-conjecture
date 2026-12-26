import SectionConjecture.LogBound.PlaneAnchor.WaistReadings
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Based loops in the union of the waist circles

Use the same starting angles for a section of the node projection and for
the positive rotations. Projecting from the complex units gives cyclicity
on each component. The integral reading one fixes a primitive generator.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {E : Type} [TopologicalSpace E] [DiscreteTopology E]

/-- Choose one point of each waist, at its prescribed angle. -/
def waistSection (z : E → Circle) : C(E, E × Circle) :=
  ⟨fun e => (e, z e), continuous_of_discreteTopology⟩

/-- Each waist point can be joined to the chosen angle. -/
theorem waistSection_joined (z : E → Circle) (w : E × Circle) :
    Joined w (waistSection z w.1) :=
  (PathConnectedSpace.joined w.2 (z w.1)).map (waistIn w.1).continuous

/-- Section and joinedness for the projection in the pinching square. -/
theorem waistSection_spec (z : E → Circle) (g : C(E × Circle, E))
    (hg : ∀ w, g w = w.1) :
    (∀ e, g (waistSection z e) = e) ∧ (∀ w, Joined w (waistSection z (g w))) :=
  ⟨fun e => hg (waistSection z e), fun w => by
    rw [hg]
    exact waistSection_joined z w⟩

/-- The points of the section meet every path component. -/
theorem waist_cover (z : E → Circle) (w : E × Circle) :
    ∃ e, Joined (e, z e) w :=
  ⟨w.1, (waistSection_joined z w).symm⟩

/-- It suffices to retract onto the component of the based loops. -/
private theorem cyclic_of_units {Y : Type} [TopologicalSpace Y] {x : Y}
    (f : C(Y, ℂˣ)) (r : C(ℂˣ, Y)) (a : ℂˣ) (hr : r a = x) (hf : f x = a)
    (hfix : ∀ q : Path x x, ∀ t : I, r (f (q t)) = q t) :
    ∃ b : Additive (FundamentalGroup Y x),
      ∀ q : Path x x, ∃ k : ℤ, loopClass q = k • b := by
  subst x
  let F := MonoidHom.toAdditive (FundamentalGroup.map r a)
  let b := (windEquiv a).symm 1
  refine ⟨F b, fun q => ?_⟩
  let p : Path a a := (q.map f.continuous).cast hf.symm hf.symm
  have hp : p.map r.continuous = q := Path.ext (funext (hfix q))
  have hw : loopClass p = wind p • b := by
    apply (windEquiv a).injective
    rw [map_zsmul, windEquiv_loopClass]
    simp [b]
  refine ⟨wind p, ?_⟩
  rw [← map_zsmul, ← hw]
  change loopClass q = loopClass (p.map r.continuous)
  rw [hp]

private theorem waist_cyclic (e : E) (z : Circle) :
    ∃ b : Additive (FundamentalGroup (E × Circle) (e, z)),
      ∀ q : Path (e, z) (e, z), ∃ k : ℤ, loopClass q = k • b := by
  let h : ℂˣ ≃ₜ (Circle × Set.Ioi (0 : ℝ)) :=
    unitsHomeomorphNeZero.trans (homeomorphUnitSphereProd ℂ)
  let one : Set.Ioi (0 : ℝ) := ⟨(1 : ℝ), by simp⟩
  let f : C(E × Circle, ℂˣ) := ⟨fun w => h.symm (w.2, one),
    h.symm.continuous.comp (continuous_snd.prodMk continuous_const)⟩
  let r : C(ℂˣ, E × Circle) := ⟨fun v => (e, (h v).1),
    continuous_const.prodMk (continuous_fst.comp h.continuous)⟩
  have hr (w : E × Circle) : r (f w) = (e, w.2) := by
    change (e, (h (h.symm (w.2, one))).1) = _
    rw [h.apply_symm_apply]
  refine cyclic_of_units f r (f (e, z)) (hr (e, z)) rfl ?_
  intro q t
  have he : (q t).1 = e :=
    (TotallyDisconnectedSpace.eq_of_continuous _ (continuous_fst.comp q.continuous) t 0).trans
      (congrArg Prod.fst q.source)
  rw [hr]
  exact Prod.ext he.symm rfl

/-- The positive rotations used for the readings generate all the
based loop classes, including the one on the tree waist. -/
theorem waist_gen {z : E → Circle} (u : ∀ e, Path (z e) (z e))
    (hu : ∀ e (t : I), u e t = z e * Circle.exp (2 * Real.pi * (t : ℝ)))
    (e : E) (q : Path (e, z e) (e, z e)) :
    ∃ k : ℤ, loopClass q = k • loopClass ((u e).map (waistIn e).continuous) := by
  obtain ⟨w, hw⟩ := waist_readings u hu (fun _ => (1 : ℤ))
  obtain ⟨b, hb⟩ := waist_cyclic e (z e)
  obtain ⟨m, hm⟩ := hb ((u e).map (waistIn e).continuous)
  obtain ⟨n, hn⟩ := hb q
  let χ := character (e, z e) w
  have h1 : m * χ b = 1 := by
    rw [← Int.zsmul_eq_mul, ← map_zsmul, ← hm]
    exact hw e
  refine ⟨n * χ b, hn.trans ?_⟩
  refine Eq.trans ?_ (congrArg (fun c => (n * χ b) • c) hm.symm)
  change n • b = (n * χ b) • m • b
  rw [← mul_zsmul, mul_assoc, mul_comm (χ b), h1, mul_one]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
