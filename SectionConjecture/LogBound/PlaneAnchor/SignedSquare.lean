import SectionConjecture.LogBound.PlaneAnchor.FermatGraph
import SectionConjecture.LogBound.PlaneAnchor.SignedLift
import SectionConjecture.LogBound.PlaneAnchor.SquareAngle
import SectionConjecture.LogBound.PlaneAnchor.Fermat

/-!
# Continuing the specific alternating square

The signed parametrization uses the order of the four paths in
FermatGraph.square and the same half-rotation as the deformation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open scoped unitInterval
variable {d : ℕ} [NeZero d]

/-- Simultaneous choices before taking the small fibre. -/
structure TracedSquare (d : ℕ) [NeZero d] where
  R : ℝ → ℝ → ℂ
  cont : ContinuousOn (Function.uncurry R) (Set.Ici 0 ×ˢ Set.univ)
  inj : Function.Injective (R 1)
  origin : R 1 0 = rot d
  eqn : ∀ h t : ℝ, 0 ≤ h → deform d (rot d * h) (R h t) = (t : ℂ) ^ 2
  α : C(I, ℝ)
  start : α 0 = 0
  finish : α 1 = 1
  initial : ∀ t : I, ((FermatGraph.square d 0 0) t).val =
    (R 0 (Real.sin (2 * Real.pi * α t)), R 0 (Real.cos (2 * Real.pi * α t)))

theorem rot_square (d : ℕ) : rot d ^ 2 = FermatGraph.ζ d := by
  rw [rot, FermatGraph.ζ, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem traced_square (hd : 3 ≤ d) (hr : rot d ^ d = -1) : Nonempty (TracedSquare d) := by
  obtain ⟨z, hc, hz, hR, he, hu⟩ := upper_branch d hd
  have hn : ‖rot d‖ = 1 := Circle.norm_coe (Circle.exp (Real.pi / d))
  obtain ⟨cont, hi, eqn, h0⟩ := signed_lift hd hr hn z hc hz hR
    (fun h s hh hs => he h s hh hs.le) hu
  have hrot (t : ℝ) : signedLift (rot d) z 0 t =
      (if t < 0 then FermatGraph.ζ d else 1) * (↑((t ^ 2) ^ (1 / (d : ℝ))) : ℂ) := by
    rw [h0, rot_square]
  obtain ⟨α, hα₀, hα₁, h⟩ := square_angle (FermatGraph.arcAt d 0 0)
    (FermatGraph.arcAt d 0 1) (FermatGraph.arcAt d 1 1) (FermatGraph.arcAt d 1 0)
    (fun w => w.val.1) (fun w => w.val.2) d (FermatGraph.ζ d) _ hrot
    (by intro t; change (FermatGraph.ζ d ^ 0 * (t : ℝ) : ℂ) = _ ∧
          FermatGraph.ζ d ^ 0 * (FermatGraph.arcY d t : ℂ) = _
        simp only [pow_zero, one_mul, FermatGraph.arcY, and_self])
    (by intro t; change _ = _ ∧ FermatGraph.ζ d ^ 1 * _ = FermatGraph.ζ d * (FermatGraph.ζ d ^ 0 * _)
        exact ⟨rfl, by simp⟩)
    (by intro t; change FermatGraph.ζ d ^ 1 * _ = FermatGraph.ζ d * (FermatGraph.ζ d ^ 0 * _) ∧
          FermatGraph.ζ d ^ 1 * _ = FermatGraph.ζ d * (FermatGraph.ζ d ^ 0 * _)
        constructor <;> simp)
    (by intro t; change FermatGraph.ζ d ^ 1 * _ = FermatGraph.ζ d * (FermatGraph.ζ d ^ 0 * _) ∧ _ = _
        exact ⟨by simp, rfl⟩)
  exact ⟨⟨_, cont, hi 1 zero_le_one, by simp [signedLift, hz 1 zero_le_one], eqn,
    α, hα₀, hα₁, fun t => Prod.ext (h t).1 (h t).2⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
