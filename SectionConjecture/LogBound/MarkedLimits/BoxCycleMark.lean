import SectionConjecture.LogBound.MarkedLimits.HorizontalPeriods

/-!
# The integral marking attached to a working period box

The lift of the fixed torus parametrization through zero is unique.
Thus the Betti coordinates can be fixed before choosing a holomorphic
projection of the rational Lie basis of the universal extension.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedLimits.SharedBox

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical TraceRows JointPlan.Centres.PeriodMarking

attribute [local instance] AGp.ExpTheory.assembled

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (c : PeriodBoxes.Coordinates A (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))

/-- Changing Lie coordinates does not change the lift of the box. -/
theorem period_independent (u : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))
    (x : Fin (2 * g) → ℝ) :
    v ((c.periods v).choose x) = u ((c.periods u).choose x) := by
  have eq : v ∘ (c.periods v).choose = u ∘ (c.periods u).choose := by
    refine ((model_abVar A).toGood.covering (base F ℂ)).eq_of_comp_eq
      (v.toContinuousLinearEquiv.continuous.comp (c.periods v).choose.continuous)
      (u.toContinuousLinearEquiv.continuous.comp (c.periods u).choose.continuous) ?_ 0 ?_
    · funext y
      simp only [Function.comp_apply]
      rw [← (c.periods v).choose_spec ((c.periods v).choose y),
        ← (c.periods u).choose_spec ((c.periods u).choose y)]
      apply congrArg c.point
      have proj (B : Trace.Basis g) :
          TraceRows.project B (B y) = fun j => (y j : AddCircle (1 : ℝ)) := by
        funext j
        rw [TraceRows.project, B.symm_apply_apply]
      exact (proj (c.periods v).choose).trans (proj (c.periods u).choose).symm
    · simp
  exact congrFun eq x

variable {k : Type} [Field k] {G : AGp (Sp k)} {ι : F →+* k}
    (a : AGp.Cart (Sp.map ι) G (model A)) {s : (Sp k).pt ℂ}
    (hs : (Sp.map ι).pt s = base F ℂ)

def realCycles : (Fin (2 * g) → ℝ) ≃ₗ[ℝ] G.Lie s :=
  (c.periods v).choose.toLinearEquiv.trans ((v.trans (a.d hs).symm).restrictScalars ℝ)

theorem realCycles_integral (x : Fin (2 * g) → ℝ) :
    realCycles c v a hs x ∈ G.lattice s ↔
      ∃ n : Fin (2 * g) → ℤ, (fun i => (n i : ℝ)) = x := by
  let z := (baseCycles c v).trans (a.dZ hs).symm
  have hz (n : Fin (2 * g) → ℤ) :
      (z n).val = realCycles c v a hs (fun i => (n i : ℝ)) := rfl
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := z.surjective ⟨realCycles c v a hs x, hx⟩
    exact ⟨n, (realCycles c v a hs).injective ((hz n).symm.trans (congrArg Subtype.val hn))⟩
  · rintro ⟨n, rfl⟩
    rw [← hz]
    exact (z n).property

def boxMark : G.Mark s (Fin (2 * g)) :=
  AGp.Mark.ofIntegral (realCycles c v a hs) (realCycles_integral c v a hs)

theorem boxMark_integral : (boxMark c v a hs).Integral :=
  realCycles_integral c v a hs

theorem boxMark_real (u : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))
    (x : Fin (2 * g) → ℝ) :
    a.d hs ((boxMark c v a hs).real x) = u ((c.periods u).choose x) := by
  change a.d hs ((a.d hs).symm (v ((c.periods v).choose x))) = _
  rw [LinearEquiv.apply_symm_apply, period_independent c v u]

variable (π : G.Lie s ≃ₗ[ℂ] (Fin (2 * g / 2) → ℂ))

/-- The complex coordinates dictated by the adapted first half. -/
def atProjection : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ) :=
  (LinearEquiv.piCongrLeft ℂ (fun _ => ℂ)
    (finCongr (Nat.mul_div_cancel_left g (by decide : 0 < 2)).symm)).trans
      (π.symm.trans (a.d hs))

theorem projected_log {y : G.Lie s} {z : Trace.Space g}
    (hy : a.d hs y = atProjection a hs π z) :
    π y = logFromBox z := by
  have eq : y = π.symm (logFromBox z) := (a.d hs).injective hy
  rw [eq, LinearEquiv.apply_symm_apply]

/-- This is the cycle hypothesis of the standard panel comparison,
with the marking fixed before the projection was chosen. -/
theorem boxMark_cycles (hm : (boxMark c v a hs).Integral) (i : Fin (2 * g)) :
    π ((boxMark c v a hs).int hm (Pi.single i 1)).val =
      fromBox (c.periods (atProjection a hs π)).choose (Pi.single i 1) := by
  rw [AGp.Mark.int_single, AGp.Mark.coe_basisInt, ← AGp.Mark.real_single]
  exact projected_log a hs π (boxMark_real c v a hs (atProjection a hs π) (Pi.single i 1))

end SectionConjecture.LogBound.MarkedLimits.SharedBox
