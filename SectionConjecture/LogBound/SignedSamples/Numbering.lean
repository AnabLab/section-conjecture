import SectionConjecture.LogBound.Volume.Pivots

/-!
# Identify the two normalized lists by a bijection

Lemma 22.4 and the addendum. A test of the mean is insensitive to a change of numbering.
-/

namespace SectionConjecture.LogBound.SignedSamples

noncomputable section

open Volume
variable {h q r : ℕ} {R S T : ℝ} {x : Fin h → ℝ} {y : Fin q → ℝ} {z : Fin r → ℝ}

/-- Two orderings and two choices of signal units for one list.
The correspondence includes all lifts, markings and windows. -/
def Same (R S : ℝ) (x : Fin h → ℝ) (y : Fin q → ℝ) : Prop :=
  ∃ e : Fin h ≃ Fin q, ∀ i, x i / R = y (e i) / S

namespace Same

/-- No renumbering is required when using the original list. -/
theorem refl (R : ℝ) (x : Fin h → ℝ) : Same R R x x := ⟨Equiv.refl _, fun _ => rfl⟩

/-- A match may be used in either direction. -/
theorem symm (h : Same R S x y) : Same S R y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i => by simpa only [e.apply_symm_apply] using (he (e.symm i)).symm⟩

/-- Transport the sheet correspondence through a third list,
for instance the matched internal list on the common row. -/
theorem trans (h : Same R S x y) (k : Same S T y z) : Same R T x z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.trans f, fun i => (he i).trans (hf (e i))⟩

/-- The common mean is preserved by the full bijection. -/
theorem mean (m : Same R S x y) : score R x = score S y := by
  obtain ⟨e, he⟩ := m
  have hc : (h : ℝ) = q := by
    have heq : h = q := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    exact_mod_cast heq
  unfold score
  rw [← Equiv.sum_comp e (fun i => (q : ℝ)⁻¹ * (y i / S))]
  exact Finset.sum_congr rfl fun i _ => by rw [hc, he]

end Same

end
end SectionConjecture.LogBound.SignedSamples
