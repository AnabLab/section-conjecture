import SectionConjecture.LogBound.PadicMatch.Equivariance
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ChangeProof

/-!
# Invariance of short-step errors under changes of marking
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open scoped Matrix.Norms.L2Operator

variable {S : Bottom} {P : MarkedChart S} {X : Type}
  [Fintype X] [DecidableEq X]
  (σ : qbar →+* ℂ) (ρ : P.G →* Equiv.Perm X) (D m : ℕ)
  (u v : P.G) (x y : P.F.A →+* ℂ)

/-- Changing the aligned markings of a short step by deck transformations preserves
the operator-norm error. The ideal change composes the inverse input permutation with
the output permutation and fixes the mode indices. See [M] 7186–7279 and 8121–8227
and trcal 289–312. -/
theorem step_push_error_eq :
    ‖step σ ρ D m (P.F.push u x) (P.F.push v y) -
        ((ρ v * (ρ u)⁻¹).prodCongr (.refl (Fin D))).pmat ℂ‖ =
      ‖step σ ρ D m x y - 1‖ := by
  have ht : step σ ρ D m (P.F.push u x) (P.F.push v y) =
      Jet.turn (ρ u) (ρ v) D (step σ ρ D m x y) := by
    rw [PadicMatch.step_push σ D m (ρ := ρ) (map_mul ρ), Jet.turn, Equiv.reindex_pmat]
    simp only [PadicMatch.shearMat_eq_pmat, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.pmat_prodCongr, Equiv.pmat_refl, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [ht, ← Jet.modes_pmat]
  exact Jet.norm_turn _ _ _ _

/-- An aligned short-step bound in both directions gives the same bound at the marked
ends, with inverse ideal permutations in the two directions. In particular this retains the
exponential error at the centre of the annulus in [M] 7186–7279 and 8121–8227
and trcal 289–312. -/
theorem steps_push_error_le (ε : ℝ)
    (hf : ‖step σ ρ D m x y - 1‖ ≤ ε) (hb : ‖step σ ρ D m y x - 1‖ ≤ ε) :
    ‖step σ ρ D m (P.F.push u x) (P.F.push v y) -
        ((ρ v * (ρ u)⁻¹).prodCongr (.refl (Fin D))).pmat ℂ‖ ≤ ε ∧
      ‖step σ ρ D m (P.F.push v y) (P.F.push u x) -
          (((ρ v * (ρ u)⁻¹)⁻¹).prodCongr (.refl (Fin D))).pmat ℂ‖ ≤ ε := by
  refine ⟨le_trans (step_push_error_eq σ ρ D m u v x y).le hf, ?_⟩
  have hp : (ρ v * (ρ u)⁻¹)⁻¹ = ρ u * (ρ v)⁻¹ := by rw [mul_inv_rev, inv_inv]
  rw [hp]
  exact le_trans (step_push_error_eq σ ρ D m v u y x).le hb

end SectionConjecture.LogBound.MovingGates.Vertical
