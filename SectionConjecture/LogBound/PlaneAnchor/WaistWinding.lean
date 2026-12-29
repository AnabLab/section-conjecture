import SectionConjecture.LogBound.PlaneAnchor.OneWaist
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import Mathlib.Tactic.Ring

/-!
# Winding in a nodal cylinder

For trperiod, Lemma `lem:gen`, C2.13 of #2721, compare a loop confined to a
neck with a positive waist. Their base points and radial coordinates may
differ. The same signed integer compares all rational cohomology readings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

private theorem cylinder_winding {b z : I × Circle} (q : Path b b) (δ : Path z z)
    (pos : ∀ t, (δ t).2 = z.2 * Circle.exp (2 * Real.pi * (t : ℝ))) :
    ∃ k : ℤ, ∀ w : cohom ℚ (I × Circle) 1, loopValue q w = k • loopValue δ w := by
  have hc : Continuous fun y : I × Circle => Circle.toUnits y.2 :=
    Units.isEmbedding_val₀.continuous_iff.mpr (continuous_subtype_val.comp continuous_snd)
  let F : C(I × Circle, ℂˣ) :=
    ⟨fun y => (Circle.toUnits z.2)⁻¹ * Circle.toUnits y.2, continuous_const.mul hc⟩
  have turn : loopValue (A := ℚ) (δ.map F.continuous) = loopValue genLoop := by
    apply loopValue_congr
    intro t
    change (Circle.toUnits z.2)⁻¹ * Circle.toUnits (δ t).2 = genLoop t
    rw [pos, map_mul, inv_mul_cancel_left, genLoop_apply]
    apply Units.ext
    change (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℝ))
    rw [Circle.coe_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    ring
  refine ⟨wind (q.map F.continuous), fun w => ?_⟩
  -- The positive waist detects the entire class on the cylinder.
  have hw : w = (pull ℚ F).H 1 (windClass (loopValue δ w)) := by
    apply sub_eq_zero.mp
    refine (annulus_detect (A := ℚ) δ ⟨Subtype.val, continuous_subtype_val⟩
      rfl rfl pos _).mp ?_
    rw [map_sub, loopValue_pull, turn, genLoop_windClass, sub_self]
  calc
    loopValue q w = loopValue q ((pull ℚ F).H 1 (windClass (loopValue δ w))) :=
      congrArg (loopValue q) hw
    _ = _ := by rw [loopValue_pull, loopValue_windClass]

/-- A loop in an embedded cylinder reads as a single integral multiple of
a positive waist, independently of the cohomology class. -/
theorem loopValue_on_cylinder {Y : Type} [TopologicalSpace Y]
    (e : C(I × Circle, Y)) (he : Topology.IsEmbedding e) {x : Y} (γ : Path x x)
    (inside : ∀ t, γ t ∈ Set.range e) {z : I × Circle} (δ : Path z z)
    (pos : ∀ t, (δ t).2 = z.2 * Circle.exp (2 * Real.pi * (t : ℝ))) :
    ∃ k : ℤ, ∀ w : cohom ℚ Y 1, loopValue γ w = k • loopValue (δ.map e.continuous) w := by
  choose f hf using (show ∀ t, ∃ v, e v = γ t from inside)
  have cont : Continuous f :=
    he.continuous_iff.mpr (γ.continuous.congr fun t => (hf t).symm)
  have close : f 1 = f 0 := he.injective (by rw [hf, hf, γ.target, γ.source])
  let q : Path (f 0) (f 0) := ⟨⟨f, cont⟩, rfl, close⟩
  have eq : loopValue (A := ℚ) γ = loopValue (q.map e.continuous) :=
    loopValue_congr fun t => (hf t).symm
  obtain ⟨k, hk⟩ := cylinder_winding q δ pos
  refine ⟨k, fun w => ?_⟩
  rw [eq, ← loopValue_pull, ← loopValue_pull]
  exact hk _

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
