import SectionConjecture.LogBound.PlaneAnchor.SmoothCylinder
import SectionConjecture.LogBound.PlaneAnchor.TurnValue

/-!
# Paths on the logarithmic cylinder

A continuous chart on the cylinder gives the crossing, the crossing after
one turn and the initial waist. The same paths work for every cocycle.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X]

/-- The chart need only be continuous on the given cylinder. The readings can be
the affine coordinates or the points themselves. -/
theorem neck_paths {Z : Type} (a b L : ℂ) (read : X → Z) (Y : ℂ × ℂ → Z)
    (f : C(I × Circle, X))
    (hf : ∀ u, read (f u) = Y (neck a b L u)) :
    ∃ p q : Path (f (0, 1)) (f (1, 1)), ∃ w : Path (f (0, 1)) (f (0, 1)),
      (∀ u : I, read (p u) = Y (traverse a b L u)) ∧
      (∀ u : I, read (q u) = Y (traverse a b (L + spin) u)) ∧
      (∀ u : I, read (w u) = Y (traverse a (b * Complex.exp L) spin u)) ∧
      ∀ {A : Type} [AddCommGroup A] {c : (cochain A X).E 1},
        (cochain A X).Cycle c → pathEval q c = pathEval p c + pathEval w c := by
  let ζ : C(I, Circle) := ⟨fun t => Circle.exp ((t : ℝ) * (2 * Real.pi)), by fun_prop⟩
  have h₀ : ζ 0 = 1 := by simp [ζ]
  have h₁ : ζ 1 = 1 := by simp [ζ]
  have hζ (u : I) : (ζ u : ℂ) = Complex.exp ((u : ℝ) * spin) := by
    simp [ζ, Circle.coe_exp, spin, mul_assoc]
  have hinv (u : I) : Complex.exp ((1 - ((u : ℝ) : ℂ)) * spin) = (ζ u : ℂ)⁻¹ := by
    rw [hζ, sub_mul, one_mul, Complex.exp_sub, spin, Complex.exp_two_pi_mul_I, one_div]
  let p : Path (f (0, 1)) (f (1, 1)) := ⟨⟨fun u => f (u, 1), by fun_prop⟩, rfl, rfl⟩
  let q : Path (f (0, 1)) (f (1, 1)) :=
    ⟨⟨fun u => f (u, ζ u), by fun_prop⟩, by simp [h₀], by simp [h₁]⟩
  let w : Path (f (0, 1)) (f (0, 1)) :=
    ⟨⟨fun u => f (0, ζ u), by fun_prop⟩, by simp [h₀], by simp [h₁]⟩
  have hp (u : I) : read (p u) = Y (traverse a b L u) := by
    change read (f (u, 1)) = _
    simp [hf, neck_rotated]
  have hq (u : I) : read (q u) = Y (traverse a b (L + spin) u) := by
    change read (f (u, ζ u)) = _
    rw [hf, neck_rotated]
    simp only [traverse, mul_add, Complex.exp_add, hinv, ← hζ, mul_assoc]
  have hw (u : I) : read (w u) = Y (traverse a (b * Complex.exp L) spin u) := by
    change read (f (0, ζ u)) = _
    rw [hf, neck_rotated]
    simp [traverse, hinv, ← hζ]
  refine ⟨p, q, w, hp, hq, hw, ?_⟩
  intro A _ c hc
  have hz (u : I) : ζ u = Circle.exp (2 * Real.pi * (u : ℝ)) := by
    simp [ζ, mul_comm]
  exact twist_start hc f ⟨Subtype.val, continuous_subtype_val⟩ rfl rfl p q w
    (fun _ => rfl) (fun u => congrArg (fun z => f (u, z)) (hz u))
    (fun u => congrArg (fun z => f (0, z)) (hz u))

end SectionConjecture.LogBound.PlaneAnchor.Node
