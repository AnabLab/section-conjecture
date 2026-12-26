import SectionConjecture.LogBound.MovingGates.Vertical.Gate
import SectionConjecture.LogBound.PadicMatch.Compare
import SectionConjecture.LogBound.PadicMatch.Equivariance

/-!
# Change of marking at either end of a path
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts AnnularComparison Rect

/-- Two lifts over the same base point and line coordinate give end steps related by
one permutation of the main labels. The interior marking at the other end of each step is
held fixed, so the permutation multiplies on the input side on entering and on the output
side on leaving. This is the change of sheet used in [M] 8121–8227 and trcal 289–312,
with the spectator labels fixed as in [M] §K3.1. -/
theorem end_steps_change {S : Bottom} {P : MarkedChart S} {M E : Type}
    [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
    (σ : qbar →+* ℂ) (ρ : P.G →* Equiv.Perm (M × E)) (D m : ℕ) {n : ℕ}
    (v : Fin (n + 1) → P.F.A →+* ℂ)
    (hρ : ∀ g, ∃ p : Equiv.Perm M, ρ g = p.prodCongr (.refl E))
    (a : S.A →+* ℂ) (c w : ℂ) {x y : P.F.A →+* ℂ}
    (hx : x.comp (Jet.origin S.C P.F) = a ∧ x (Jet.coord S.C P.F) = c + w)
    (hy : y.comp (Jet.origin S.C P.F) = a ∧ y (Jet.coord S.C P.F) = c + w) :
    ∃ p : Equiv.Perm M, ∀ rev,
      enterStep σ ρ D m v rev x =
          enterStep σ ρ D m v rev y * (pm ℂ (Rect.turn p)).val ∧
        (pm ℂ (Rect.turn p)).val * leaveStep σ ρ D m v rev x =
          leaveStep σ ρ D m v rev y := by
  obtain ⟨g, hg, _⟩ := PadicMatch.existsUnique_push_eq P (y := y) (z := x)
    (fun s => RingHom.congr_fun (hy.1.trans hx.1.symm) s) (hy.2.trans hx.2.symm)
  obtain ⟨p, hp⟩ := hρ g
  -- The diagonal frame's deck law uses contravariant permutation matrices.
  -- With x the translate of y, the input matrix denotes the inverse permutation.
  have hm : (shearMat D (ρ g) : Matrix (Ax M E (Fin D)) (Ax M E (Fin D)) ℂ) =
      (pm ℂ (Rect.turn p⁻¹)).val := by
    simp only [PadicMatch.shearMat_eq_pmat, hp, Rect.turn, pm_val, Equiv.Perm.inv_def,
      Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.pmat_prodCongr, Equiv.pmat_refl]
  refine ⟨p⁻¹, fun rev => ?_⟩
  rw [← hm]
  dsimp only [enterStep, leaveStep]
  constructor
  · -- Enter at the moving mark. Its change multiplies the input, while the target is fixed.
    simpa only [hg, Torsor.push_one, map_one, inv_one, PadicMatch.shearMat_one, one_mul] using
      PadicMatch.step_push σ D m (ρ := ρ) (map_mul ρ) g 1 y
        (if rev then v (Fin.last n) else v 0)
  · -- Leave at the moving mark. The inverse output change cancels on the left.
    have h := PadicMatch.step_push σ D m (ρ := ρ) (map_mul ρ) 1 g
      (if rev then v 0 else v (Fin.last n)) y
    rw [Torsor.push_one, hg, map_one, PadicMatch.shearMat_one, mul_one] at h
    rw [h, ← mul_assoc, PadicMatch.shearMat_mul_inv, one_mul]

end SectionConjecture.LogBound.MovingGates.Vertical
