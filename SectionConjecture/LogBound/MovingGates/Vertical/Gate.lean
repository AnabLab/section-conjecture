import SectionConjecture.LogBound.MovingGates.Vertical.Middle
import SectionConjecture.LogBound.MovingGates.Vertical.Sky

/-!
# Vertical orbits of the actual doubled gate

The fixed vertices and the two moving end markings are those of the
marked path in trmark 269–305. On a vertical slice the interior
markings, including both adjacent to the moving mark, stay fixed.
Apply the inverse-disk calculation before integrating in trcal 289–312.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open PuiseuxBounds VolumeComparison MarkedCharts Exterior AnnularComparison Rect

variable {S : Bottom} {P : MarkedChart S} {M E : Type}
  [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
  (σ : qbar →+* ℂ) (ρ : P.G → Equiv.Perm (M × E)) (D m : ℕ) {n : ℕ}
  (v : Fin (n + 1) → P.F.A →+* ℂ)

/-- Enter the fixed path from the variable mark, in the chosen direction. -/
def enterStep (rev : Bool) (x : P.F.A →+* ℂ) :=
  step σ ρ D m x (if rev then v (Fin.last n) else v 0)

/-- Return to the variable mark from the opposite end of the fixed path. -/
def leaveStep (rev : Bool) (x : P.F.A →+* ℂ) :=
  step σ ρ D m (if rev then v 0 else v (Fin.last n)) x

/-- At the centre and on the rim, the path closes at its moving mark
and has the same fixed interior list. -/
def fixedMiddle (γ : Fin (n + 3) → P.F.A →+* ℂ) : Prop :=
  γ (Fin.last (n + 2)) = γ 0 ∧ ∀ j : Fin (n + 1), γ j.castSucc.succ = v j

/-- The gate on the actual path and its inverse satisfy the common
pole estimate. The affine bound in `D` counts only the moving end steps
and is independent of the number of fixed steps. -/
theorem sky_gate {B : BlaschkeData} {lit : ℂ → (P.F.A →+* ℂ) → Prop} {c W : ℕ}
    (shear : Fin (n + 3) → Equiv.Perm (M × E))
    (hfirst : shear 0 = 1) (hlast : shear (Fin.last (n + 2)) = 1)
    (ends : Ends B lit (enterStep σ ρ D m v) (leaveStep σ ρ D m v) (c * D + W))
    (γ : Fin (n + 3) → P.F.A →+* ℂ) (δ : Circle → Fin (n + 3) → P.F.A →+* ℂ)
    (hγ : fixedMiddle v γ) (hδ : ∀ θ, fixedMiddle v (δ θ))
    (hc : lit 1 (γ 0)) (hr : ∀ θ, lit (B.cp / (B.halo.turn θ : ℂ)) (δ θ 0)) :
    Sky B M E (Bool × Fin D) (6 * c * D + (6 * W + 3))
      (gate σ ρ D m shear γ).val (fun θ => (gate σ ρ D m shear (δ θ)).val) := by
  obtain ⟨A, F, h⟩ := exists_forward_backward_middle σ ρ D m n shear hfirst hlast v
  obtain ⟨hf, hb⟩ := h γ (γ 0) rfl hγ.1 hγ.2
  have ht (θ : Circle) := h (δ θ) (δ θ 0) rfl (hδ θ).1 (hδ θ).2
  simp only [gate, hf, hb, fun θ => (ht θ).1, fun θ => (ht θ).2]
  exact ends.sky A F hc (fun θ => δ θ 0) hr

end
end SectionConjecture.LogBound.MovingGates.Vertical
