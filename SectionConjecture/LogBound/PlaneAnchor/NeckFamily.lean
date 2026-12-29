import SectionConjecture.LogBound.PlaneAnchor.PlaneCylinder
import SectionConjecture.LogBound.PlaneAnchor.Smoothing

/-!
# Closed necks over a lifted family

The angular parametrization varies continuously with the base and the chosen
logarithm. Adding a turn to the logarithm rotates each intermediate circle
while preserving both boundary parametrizations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {C : Chart S G} {F : Pencil S G} {r : ℝ} {u v : ℂ}

/-- Joint continuity on the entire closed cylinder in the original plane coordinates. -/
theorem Cylinder.continuous_family {X : Type} [TopologicalSpace X]
    {y : X → S × G × ℂ} {L : X → ℂ} (hy : Continuous y) (hL : Continuous L)
    (W : ∀ i, C.Window F (y i) r)
    (M : ∀ i, C.Cylinder F (y i) u v (neck u v (L i)))
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (h : ∀ i, (L i).re < 0) :
    Continuous (fun t : X × I × Circle => (M t.1).map t.2) := by
  let f (t : X × I × Circle) := neck u v (L t.1) t.2
  have hf : Continuous f :=
    continuous_neck continuous_const continuous_const (hL.comp continuous_fst)
      continuous_snd.fst continuous_snd.snd
  have hc : Continuous (fun t => C.xy (y t.1, f t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨_, h₁, h₂⟩ := neck_bounds u v (L t.1) (h t.1).le t.2
    have ht : ‖f t‖ ≤ r := by
      rw [Prod.norm_def]
      exact max_le (h₁.trans hu) (h₂.trans hv)
    exact ((W t.1).inverse _ ht).continuousAt.comp
      (f := fun s : X × I × Circle => (y s.1, f s))
      ((hy.comp continuous_fst).prodMk hf).continuousAt
  exact hc.congr fun t => ((M t.1).apply t.2).symm

omit [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {y : S × G × ℂ} {L : ℂ}
  (m : C.Cylinder F y u v (neck u v L))
  (n : C.Cylinder F y u v (neck u v (L + spin)))

/-- Increasing the logarithm by one turn rotates the circle at time t by 2πt. -/
theorem Cylinder.turn (t : I) (z : Circle) :
    n.map (t, z) = m.map (t, Circle.exp (2 * Real.pi * (t : ℝ)) * z) := by
  have phase : (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ) = Complex.exp ((t : ℂ) * spin) := by
    rw [Circle.coe_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, spin]
    congr 1
    ring
  have complement : Complex.exp ((1 - (t : ℂ)) * spin) = (Complex.exp ((t : ℂ) * spin))⁻¹ := by
    rw [sub_mul, one_mul, Complex.exp_sub, spin, Complex.exp_two_pi_mul_I, one_div]
  rw [n.apply, m.apply, neck_rotated, neck_rotated, Circle.coe_mul, phase]
  simp only [traverse, mul_add, Complex.exp_add, complement, mul_inv_rev]
  congr 3 <;> ring

/-- A turn fixes the initial boundary circle pointwise. -/
theorem Cylinder.turn_start (z : Circle) : n.map (0, z) = m.map (0, z) := by
  simpa using m.turn n 0 z

/-- A turn fixes the final boundary circle pointwise. -/
theorem Cylinder.turn_finish (z : Circle) : n.map (1, z) = m.map (1, z) := by
  simpa using m.turn n 1 z

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
