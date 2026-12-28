import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.InternalSheets.GateEndpoints

/-!
# Recovering the score estimates of an H key

Every window occurs in the original ordered rows. At one label
extract the reserved score bounds of the whole key, including
both fills, before the strike has been chosen.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

open OAI.NumberTheory.Transcendence VolumeComparison Schanuel.Pairing Pivot
open InternalSheets FullRows PriceRows

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {n j h o : ℕ} {M : ℝ}
  (g : GateBlock hk n j h o M) {X : Type} [Fintype X] [DecidableEq X]
  {B : Scored.Bank X} {I J : Type} {u v : Term (Atom I J)}
  {w : ℕ} {μ : Type} (order : Fin h ≃ μ × Fin w)
  (row : Fin h → SheetRow B u v g.L g.K)

omit [DecidableEq X] in
/-- The marked block of a single label controls the two branches
and the fills at all window positions, including repeated lifts. -/
theorem sheet_limits (hr : ∀ i, g.rows i = (row i).data) (C₁ C₂ : Fin w → ℝ)
    (h₁ : ∀ i, (row i).C₁ = C₁ (order i).2) (h₂ : ∀ i, (row i).C₂ = C₂ (order i).2) :
    let e := units hk n j
    (∀ l, |((Branch.compile u).label l).2| ≤ e.R * (g.N - M)) ∧
    (∀ l, |((Branch.compile v).label l).2| ≤ e.R * (g.N - M)) ∧
    (∀ i, |C₁ i| ≤ e.R * (g.N - M)) ∧ (∀ i, |C₂ i| ≤ e.R * (g.N - M)) := by
  let i₀ : Fin h := ⟨0, g.pos⟩
  have hb (i) : (row i).data.AtMesh (units hk n j) g.N M g.s g.R := hr i ▸ g.bound i
  have atWindow (j : Fin w) :
      ∃ i, (row i).C₁ = C₁ j ∧ (row i).C₂ = C₂ j := by
    refine ⟨order.symm ((order i₀).1, j), ?_, ?_⟩
    · rw [h₁, order.apply_symm_apply]
    · rw [h₂, order.apply_symm_apply]
  refine ⟨(hb i₀).first, (hb i₀).second, fun j => ?_, fun j => ?_⟩
  · obtain ⟨i, hi, -⟩ := atWindow j
    rw [← hi]
    exact (hb i).fill₁
  · obtain ⟨i, -, hi⟩ := atWindow j
    rw [← hi]
    exact (hb i).fill₂

end SectionConjecture.LogBound.SignedSamples.GateBlock
