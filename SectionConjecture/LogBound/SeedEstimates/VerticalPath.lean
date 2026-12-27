import SectionConjecture.LogBound.SeedEstimates.WireCrossing
import SectionConjecture.LogBound.SeedEstimates.RowPlacement
import SectionConjecture.LogBound.SeedEstimates.CuspLifts

/-!
# Vertical witnesses on the issued wires

Trmark 177–182 and trcal 289–312. The actual path returns to the
same formal sheet. Use zero arcs at the intervening vertices. Only
the path at displacement one needs a short-edge comparison, with
the original single-register action and labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical PeriodCalibration Real
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : Letters w} {wet : w.Wet} {D d : ℕ}

/-- The support calculation required only at a zero arc. -/
def ZeroArc : Prop :=
  ∀ {S : Bottom} {M : MarkedChart S} {U : Coords S} {c : S.A}
    {χ : M.F.A →+* Puiseux U.Var qbar}, IsVertex M U c 0 χ →
      ∀ f, ∀ i ∈ (χ f).support, i none = 0

/-- The reference path on each actual horizontal fibre. The cost of
the transported shear uses only the common determinant bound. -/
structure Letters.Path (u : Letters w) (wet : w.Wet) (D : ℕ) : Prop where
  start : w.r.centre 0 = w.S.c
  arc : w.r.arc 0 = Polynomial.X
  middle (j) : j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0
  closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1
  small : 4 * exp (-ℓ.S false) ≤ 1
  clear (x) : ∀ j ∈ w.S.C.holes, foot wet x j = foot wet x w.S.c ∨
    4 * exp (-ℓ.S false) ≤ ‖foot wet x j - foot wet x w.S.c‖
  apart (x) : ∀ j ∈ w.S.C.holes,
    4 * exp (-ℓ.S false) ≤ ‖foot wet x j - foot wet x w.S.c - 1‖
  steps (x) : ∃ (A : Matrix b.n b.n ℤ) (τ : Equiv.Perm b.X),
    A.det ≠ 0 ∧ A.det.natAbs ≤ D ∧
    ∃ F : Patches w.M (foot wet x),
      Letters.Crossing F (foot wet x w.S.c) u.main (placedIdeal b A τ false) u.row (lift wet x 1)

/-- The vertical comparison simultaneously on every angle, width and
page, using the unrelabelled visits of the full algebraic wire. -/
theorem Letters.Path.vertical (h : u.Path wet D) (zero : ZeroArc)
    (rows : Reduces b.n D d) : w.Vertical wet d := by
  have norm : ‖(exp (-ℓ.S false) : ℂ)‖ = exp (-ℓ.S false) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  refine ⟨foot wet, fun x => foot wet x w.S.c, fun _ => exp (-ℓ.S false),
    rootHalo (ℓ.e false), fun _ => norm, h.small, ?_, ?_, ?_⟩
  · simp only [norm]
    exact h.clear
  · simp only [norm]
    exact h.apart
  intro x
  obtain ⟨A, τ, det, size, F, path⟩ := h.steps x
  obtain ⟨g, eq, bound⟩ := rows A det size
  refine ⟨g.val * A, PeriodCalibration.labels b g * τ, eq.trans_ne det, bound, F, fun l i => ?_⟩
  simp only [placedIdeal_mul]
  rw [show w.shear l i = _ from funext (u.shear l i)]
  refine path.read (δ := lift wet x) (lift_base wet x 1) ?_ ?_
    (lift_rim wet h.start h.arc x) l i _ (u.action l i)
  · intro θ
    apply RingHom.ext
    intro f
    simp only [lift, evalMarkings_apply, marks, substMarking_apply, h.closed]
  · intro θ j hj hlast
    have hv := congrArg (fun a => IsVertex w.M w.U (w.r.centre j) a (w.γ j).1)
      (h.middle j hj hlast)
    exact lift_interior wet x θ j (zero (hv.mp (w.γ j).2))

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
