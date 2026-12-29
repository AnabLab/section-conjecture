import SectionConjecture.LogBound.TateSeeds.Rename
import SectionConjecture.LogBound.MovingGates.Route

/-!
# Restriction of the coefficient field of a renamed gate

For the scalar seeds the common field is chosen using the gates
after insertion in the two-variable pool. Test coefficients on
padded exponents to recover descent for the original gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux

variable {I J K X : Type} [Field K] (ψ : I ↪ J) (φ : K →+* qbar)

namespace FullRows

/-- The coefficient at a padded exponent recovers the original coefficient. -/
theorem onM_of_rename {M : Matrix X X (Puiseux I qbar)}
    (h : OnM φ (M.map (Puiseux.rename ψ))) : OnM φ M := by
  rw [onM_iff] at h ⊢
  intro i j
  rw [mem_range_up_iff]
  intro a
  simpa using (mem_range_up_iff φ _).mp (h i j) (pad ψ a)

variable [Fintype X] [DecidableEq X]

/-- Descent of a gate and its inverse preserves the original slots.
Only the field test on the larger matrix is needed. -/
theorem downU_rename (u : Air I qbar X)
    (f : OnM φ (renameGate ψ u).val) (b : OnM φ ((renameGate ψ u)⁻¹).val) :
    downU φ (renameGate ψ u) = renameGate ψ (downU φ u) := by
  rw [renameGate_val] at f
  rw [renameGate_inv_val] at b
  have e := (downU_spec φ u (onM_of_rename ψ φ f) (onM_of_rename ψ φ b)).1
  conv_lhs => rw [← e, renameGate_upU]
  exact downU_up φ _

end FullRows

open FullRows MarkedSystems HodgeBounds MarkedCharts

namespace MovingGates

variable [Fintype X] [DecidableEq X] {S : Bottom} {M : MarkedChart S} {n : ℕ}

/-- Rename the markings before forming the truncated doubled loop. -/
theorem rename_gate (ρ : M.G → Equiv.Perm X) (D m : ℕ)
    (shear : Fin (n + 1) → Equiv.Perm X) (γ : Fin (n + 1) → (M.F.A →+* Puiseux I qbar)) :
    renameGate ψ (gate HahnSeries.C ρ D m shear γ) =
      gate HahnSeries.C ρ D m shear (fun i => (Puiseux.rename ψ).comp (γ i)) := by
  have hc : (Puiseux.rename (K := qbar) ψ).comp HahnSeries.C = HahnSeries.C :=
    RingHom.ext fun _ => Puiseux.rename_C ..
  apply Units.ext
  rw [renameGate_val, gate_map, hc]

end MovingGates
end
end SectionConjecture.LogBound
