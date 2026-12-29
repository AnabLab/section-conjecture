import SectionConjecture.LogBound.PlaneAnchor.ProbeTwist
import SectionConjecture.LogBound.PlaneAnchor.Smoothing

/-!
# The Betti value of a logarithmic crossing after one turn

Moving from the twisted crossing to the original crossing with terminal
point fixed traces the positive waist at the initial point. This is the
same waist used in the integral formula for the logarithmic chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]

/-- A twist recorded by the waist at the starting point of the crossing. -/
theorem twist_start {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c)
    (f : C(I × Circle, X)) (ρ : C(I, ℝ)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)
    {x y : X} (p q : Path x y) (w : Path x x)
    (start : ∀ u, p u = f (u, 1))
    (stop : ∀ u, q u = f (u, Circle.exp (2 * Real.pi * ρ u)))
    (waist : ∀ t : I, w t = f (0, Circle.exp (2 * Real.pi * (t : ℝ)))) :
    pathEval q c = pathEval p c + pathEval w c := by
  have turn : Circle.exp (2 * Real.pi) = 1 := by
    apply Subtype.ext
    simp [Circle.coe_exp, Complex.exp_two_pi_mul_I]
  let F : C(I × I, X) :=
    ⟨fun z => f (z.2, Circle.exp (2 * Real.pi *
      ((1 - (z.1 : ℝ)) * ρ z.2 + (z.1 : ℝ)))), by fun_prop⟩
  have e := ProbeTwist.interval_square hc F q p w (Path.refl y)
    (fun u => by simp [F, stop]) (fun u => by simp [F, start, turn])
    (fun t => by simp [F, h₀, waist])
    (fun t => by simpa [F, h₁, turn] using (start 1).symm)
  rwa [pathEval_refl hc, add_zero, add_comm (pathEval w c)] at e

private lemma phase (u : ℝ) :
    (Circle.exp (2 * Real.pi * u) : ℂ) = Complex.exp (u * spin) := by
  rw [Circle.coe_exp]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, spin]
  congr 1
  ring

private lemma phase_complement (u : ℝ) :
    Complex.exp ((1 - (u : ℂ)) * spin) = (Complex.exp (u * spin))⁻¹ := by
  rw [sub_mul, one_mul, Complex.exp_sub, spin, Complex.exp_two_pi_mul_I, one_div]

/-- One full logarithmic turn adds the Betti value of the starting waist.
Only the rotated crossing cylinder needs to be continuous in the chart. -/
theorem pathEval_traverse_turn {c : (cochain A X).E 1} (hc : (cochain A X).Cycle c)
    (a b L : ℂ) (Y : ℂ × ℂ → X) (f : C(I × Circle, X))
    (hf : ∀ u : I, ∀ ζ : Circle, f (u, ζ) =
      Y ((traverse a b L u).1 * (ζ : ℂ), (traverse a b L u).2 * (ζ : ℂ)⁻¹))
    {x y : X} (p q : Path x y) (w : Path x x)
    (hp : ∀ u : I, p u = Y (traverse a b L u))
    (hq : ∀ u : I, q u = Y (traverse a b (L + spin) u))
    (hw : ∀ u : I, w u = Y (traverse a (b * Complex.exp L) spin u)) :
    pathEval q c = pathEval p c + pathEval w c := by
  refine twist_start hc f ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl p q w ?_ ?_ ?_
  · intro u
    simp [hf, hp]
  · intro u
    rw [hq, hf, phase]
    simp [traverse, mul_add, Complex.exp_add, phase_complement, mul_assoc]
  · intro u
    rw [hw, hf, phase]
    simp [traverse, phase_complement]

end SectionConjecture.LogBound.PlaneAnchor.Node
