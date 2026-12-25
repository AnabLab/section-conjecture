import SectionConjecture.LogBound.FullRows.Interface
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename

/-!
# Stored gates in more variables

A gate built in its own variables `I` is carried into a larger variable type `J` by an
injection `ψ : I ↪ J` with the same root orders (`Puiseux.rename`). Its budget is
`GrowthBudget.rename`: the slopes and the pole allowance of the new variables are zero, at every
place. This is how a gate in the cusp variable alone (the Tate seeds, [S] `seeds:tate`) keeps
slope zero in the arc parameter `t` and in the ramp (#1441, condition 2; [S] l.13293–13310).
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux

variable {I J K X : Type} [Field K] [Fintype X] [DecidableEq X]

/-- A gate renamed into more variables. -/
def renameGate (ψ : I ↪ J) {L : Type} [Field L] : Air I L X →* Air J L X :=
  Units.map (RingHom.mapMatrix (Puiseux.rename (K := L) ψ)).toMonoidHom

@[simp]
theorem renameGate_val (ψ : I ↪ J) {L : Type} [Field L] (g : Air I L X) :
    (renameGate ψ g).val = g.val.map (Puiseux.rename ψ) := rfl

theorem renameGate_inv_val (ψ : I ↪ J) {L : Type} [Field L] (g : Air I L X) :
    ((renameGate ψ g)⁻¹).val = (g⁻¹).val.map (Puiseux.rename ψ) := by
  rw [← map_inv]
  rfl

/-- Renaming the variables commutes with the change of coefficients. -/
theorem up_rename (ψ : I ↪ J) (φ : K →+* qbar) (f : Puiseux I K) :
    up φ (Puiseux.rename ψ f) = Puiseux.rename ψ (up φ f) := by
  ext a
  by_cases ha : a ∈ Set.range (pad ψ)
  · obtain ⟨b, rfl⟩ := ha
    simp
  · simp [coeff_rename_off ψ _ ha]

theorem renameGate_upU (ψ : I ↪ J) (φ : K →+* qbar) (u : Air I K X) :
    renameGate ψ (upU φ u) = upU φ (renameGate ψ u) := by
  ext x y
  simp [upU_val, up_rename]

omit [Fintype X] [DecidableEq X] in
/-- Coefficients in a subfield stay there under renaming. -/
theorem onM_rename (ψ : I ↪ J) {φ : K →+* qbar} {M : Matrix X X (Puiseux I qbar)}
    (h : OnM φ M) : OnM φ (M.map (Puiseux.rename ψ)) := by
  rw [onM_iff] at h ⊢
  intro x y
  have hxy := (mem_range_up_iff φ _).mp (h x y)
  rw [mem_range_up_iff]
  intro a
  by_cases ha : a ∈ Set.range (pad ψ)
  · obtain ⟨b, rfl⟩ := ha
    simpa using hxy b
  · rw [Matrix.map_apply, coeff_rename_off ψ _ ha]
    exact ⟨0, map_zero φ⟩

namespace Stored

variable [NumberField K] [Fintype I] [Fintype J] {d : I → ℕ+} {e : J → ℕ+} {φ : K →+* qbar} {s : GrowthBudget K d} {g : Air I qbar X}

/-- **A stored gate in more variables.** The budget is the renamed budget: the new variables
have slope and pole allowance zero at every place. -/
theorem rename (ψ : I ↪ J) (he : e ∘ ψ = d) (h : Stored φ s g) :
    Stored φ (s.rename ψ e) (renameGate ψ g) where
  on := by rw [renameGate_val]; exact onM_rename ψ h.on
  on_inv := by rw [renameGate_inv_val]; exact onM_rename ψ h.on_inv
  carries := by
    have hd : downU φ (renameGate ψ g) = renameGate ψ (downU φ g) := by
      conv_lhs => rw [← h.upU_downU, renameGate_upU]
      exact downU_up φ _
    rw [hd]
    refine ⟨?_, ?_⟩
    · rw [renameGate_val]
      exact h.carries.1.rename ψ he
    · rw [renameGate_inv_val]
      exact h.carries.2.rename ψ he

end Stored

end
end SectionConjecture.LogBound.FullRows
