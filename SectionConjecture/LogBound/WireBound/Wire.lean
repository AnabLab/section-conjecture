import SectionConjecture.LogBound.WireTensor.Tails

/-!
# A single valued wire at a finite hub

[S], Proposition `prop:cloud-templates`, for the inputs to (21.4).
The diagonal identity computes the contribution of the wire. Padding
it by a zero-cost selector and shifting its score multiplies the
upper bound by exactly the exponential of that score.
-/

open Matrix

namespace SectionConjecture.LogBound.WireBound

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Tensor.Flat Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter WireTensor

variable [HasFullValueGroup]

variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]

/-- Exact contribution of one wire to the finite-hub price. -/
theorem wire (b : ValuedVolumeData) {p : Plane} {y : ℝ} (hd : 0 < dist p (wall y)) :
    b.price.ρ ((Layout.atom p X).prod (.atom (wall y) X)) (ThermalPrice.vec (1 : Matrix X X ℂ)) =
      Real.exp (dist p (wall y) * Real.log (Fintype.card X)) := by
  have h := b.price.diag_pair hd (fun _ : X => (1 : ℂ))
  simp only [diagonal_one, map_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  rw [← Real.rpow_inv_rpow (b.price.nonneg ..) hd.ne', h,
    Real.rpow_def_of_pos (by positivity), mul_comm]

omit [DecidableEq X] in
/-- Zero-cost column operations preserve the finite-hub upper bound. -/
theorem padded (b : ValuedVolumeData) (p : Plane) {m n : PortLayout}
    {E : Matrix m.port n.port ℂ} (he : ValuedColumnCost b.t n m E 0)
    (A : Matrix X m.port ℂ) :
    b.price.ρ (n.scene p X) (ThermalPrice.vec (A * E)) ≤
      b.price.ρ (m.scene p X) (ThermalPrice.vec A) := by
  have h := b.price.kernel_right he.tpBank he.op (Layout.atom p X) A
  simpa only [Real.rpow_zero, zero_div, Real.exp_zero, Real.one_rpow, one_mul,
    PortLayout.scene] using h

/-- Exact exponential factor for the shifted wire. -/
theorem scale (b : ValuedVolumeData) (s : ℝ) :
    ν (HasFullValueGroup.exp (s / b.t)) ^ b.t = Real.exp s := by
  rw [HasFullValueGroup.ν_exp, ← Real.exp_mul, div_mul_cancel₀ _ b.tpos.ne']

/-- Transferring one wire into a tagged sum at the indicated
score costs only its original contribution and the shift. -/
theorem branch (b : ValuedVolumeData) {p : Plane} {y : ℝ}
    (hd : 0 < dist p (wall y)) (s : ℝ) {m : PortLayout} {E : Matrix X m.port ℂ}
    (he : ValuedColumnCost b.t m (.atom y X) E 0) :
    b.price.ρ (m.scene p X) (ThermalPrice.vec (dilationₚ b.t s X * E)) ≤
      Real.exp (s + dist p (wall y) * Real.log (Fintype.card X)) := by
  apply (padded b p he (dilationₚ b.t s X)).trans
  rw [PortLayout.scene, PortLayout.atom_bank]
  have h : ThermalPrice.vec (dilationₚ b.t s X) =
      HasFullValueGroup.exp (s / b.t) • ThermalPrice.vec (1 : Matrix X X ℂ) := rfl
  rw [h, b.price.smul, scale, wire b hd, Real.exp_add]

end
end SectionConjecture.LogBound.WireBound
