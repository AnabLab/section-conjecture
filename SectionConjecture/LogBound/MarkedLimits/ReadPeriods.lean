import SectionConjecture.LogBound.MarkedLimits.HorizontalPeriods
import SectionConjecture.LogBound.TorusLevels.AssignedRows

/-!
# The two path pairings in horizontal period coordinates

At the common point the value of the logarithm occurs with a minus
sign. At the torsion endpoint the rational translation cancels it
in the entire vector extension before passing to the graded piece.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits.SharedBox

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical JointPlan.Centres JointPlan.Centres.PeriodMarking Matrix

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
    (c : PeriodBoxes.Coordinates A (2 * g))
    (v : Trace.Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))
    {k : Type} [Field k] {G : AbVar k} {ι : F →+* k}
    (a : AGp.Cart (Sp.map ι) (model G) (model A)) {s : (Sp k).pt ℂ}
    (hs : (Sp.map ι).pt s = base F ℂ) (W : Vertical.Universal G g)
    (D : Module.Basis (Fin (2 * g)) k W.E.total.ratLie)
    {N M : ℕ} {reads : Trace.Space g → Trace.Space g → Prop}

local notation "Λ" => (Classical.choose (PeriodBoxes.Coordinates.periods c v))
local notation "H" => (AGp.extendBasis s D)
local notation "Ω" => omega c v a hs W D
local notation "ιΩ" => inverse c v a hs W D
local notation "ev" => even_two_mul g
local notation "graded" => periods ev (fromBox Λ)

/-- Division in the period lattice, including the vertical coordinates. -/
theorem inverse_torsion (t : W.E.total.Lie s) (n : Fin (2 * g) → ℤ) (hm : M ≠ 0)
    (ht : Ω *ᵥ (fun j => (n j : ℂ)) = M • (H).equivFun t) :
    ιΩ *ᵥ (H).equivFun t = fun j => (displacement n M j : ℂ) := by
  have h := congrArg (fun z => ιΩ *ᵥ z) ht
  change ιΩ *ᵥ (Ω *ᵥ (fun j => (n j : ℂ))) = ιΩ *ᵥ (M • (H).equivFun t) at h
  rw [mulVec_mulVec, inverse_omega, one_mulVec, mulVec_smul] at h
  funext j
  have hj : (n j : ℂ) = (M : ℂ) * ((ιΩ *ᵥ (H).equivFun t) j) := by
    simpa only [Pi.smul_apply, nsmul_eq_mul] using congrFun h j
  simp only [displacement, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]
  rw [eq_div_iff (by exact_mod_cast hm : (M : ℂ) ≠ 0), mul_comm]
  exact hj.symm

open MvPolynomial in
/-- Read the marking returned by assigned_locations. The hypotheses
on the two logarithms are supplied by horizontal_logs for that row. -/
theorem read_horizontal (logs : BoxLogs g N M Λ reads) (m : Bool → PeriodMarking ev)
    (read : logs.Read m) (r t : W.E.total.Lie s)
    (hr : a.d hs (W.E.p.d s r) = v logs.rootLog)
    (n : Fin (2 * g) → ℤ) (hm : M ≠ 0)
    (ht : Ω *ᵥ (fun j => (n j : ℂ)) = M • (H).equivFun t)
    (x : Fin (2 * g) → ℝ) (i : Fin (2 * g / 2)) :
    let X₀ : MvPolynomial (Fin (2 * g)) ℂ := X (holomorphic ev i)
    let y := fun j => (x j : ℂ)
    let shift := fun j => (displacement n M j : ℂ)
    eval y ((m false).coord X₀) =
      (graded *ᵥ (y - ιΩ *ᵥ (H).equivFun (N • r))) (holomorphic ev i) ∧
    eval y ((m true).coord X₀) =
      (graded *ᵥ (y + shift - ιΩ *ᵥ (H).equivFun t)) (holomorphic ev i) := by
  intro X₀ y shift
  obtain ⟨hc, ha⟩ := read x i
  have hN : a.d hs (W.E.p.d s (N • r)) = v (N • logs.rootLog) := by
    rw [map_nsmul, map_nsmul, hr, map_nsmul]
  constructor
  · refine hc.trans ?_
    rw [mulVec_sub, Pi.sub_apply, hol_inverse, hN, v.symm_apply_apply]
    exact congrArg (fun z => z - logFromBox (N • logs.rootLog) i)
      (periods_real ev (fromBox Λ) x i).symm
  · refine ha.trans ?_
    have hd : ιΩ *ᵥ (H).equivFun t = shift := inverse_torsion c v a hs W D t n hm ht
    rw [hd, add_sub_cancel_right]
    exact (periods_real ev (fromBox Λ) x i).symm

end
end SectionConjecture.LogBound.MarkedLimits.SharedBox
