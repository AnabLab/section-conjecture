import SectionConjecture.LogBound.LeafTemplates.Prepend

/-!
# Unused reference leaves of a common menu

Proof-TemplateProducts §§3–4 and trmean 53–88. A digit on the
one-dimensional register has zero rate. Its template stays at
the origin for every nonnegative width, so adding the digit
does not change the point on the original register.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation FlagTests

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X : Safe C.mood}
    (L : FlagTemplateLaws C) {x : Hall C X}

include L

/-- A leading digit of any nonnegative width can be carried on
the unit register. The remaining digits and the point are unchanged. -/
theorem Displays.prepend_unit {u : List ℝ} (h : Displays x u) {w : ℝ} (hw : 0 ≤ w) :
    Displays x (w :: u) := by
  have h₀ : C.ghz unitR 0 w = hallO C unitR := by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, ← L.ghz_zero,
      L.dist_ghz_sq Safe.warm_unit hw le_rfl, Safe.hasRate_unit.rate, zero_div, zero_mul]
  have hd : Prefixes (hallO C unitR) [w] := by
    rw [← h₀]
    exact Prefixes.digit w Safe.warm_unit
  exact (hd h).move ((Exchange.swap ..).trans (Exchange.right x))

/-- An unused reference leaf can display the full list of its widths. -/
theorem Displays.origin_of_nonneg (X : Safe C.mood) {u : List ℝ}
    (hu : ∀ w ∈ u, 0 ≤ w) : Displays (hallO C X) u := by
  induction u with
  | nil => exact Displays.origin C X
  | cons w u ih =>
    rw [List.forall_mem_cons] at hu
    exact (ih hu.2).prepend_unit L hu.1

/-- Keep the prescribed point on the selected leaf and use the
origin in every other slot of the same reference menu. -/
theorem Displays.fill {R : Type} (u : R → List ℝ) (r : R)
    (h : Displays x (u r)) (hu : ∀ i, ∀ w ∈ u i, 0 ≤ w) :
    ∃ y : R → Hall C X, y r = x ∧ ∀ i, Displays (y i) (u i) := by
  classical
  refine ⟨Function.update (fun _ => hallO C X) r x, by simp, fun i => ?_⟩
  rcases eq_or_ne i r with rfl | hi
  · simpa using h
  · simpa [hi] using Displays.origin_of_nonneg L X (hu i)

end
end SectionConjecture.LogBound.LeafTemplates
