import SectionConjecture.LogBound.LeafTemplates.Prepend

/-!
# The temperatures are read from the menu

Trmean 37–109. List the temperatures of the heated rows in tensor
order. The widths are fixed by the menu before a replica, a page
or a marked angle is selected.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet


/-- The digit list on forms of static seed expressions. A source or
a chord does not occur inside such an expression. -/
def heat (k : ℝ) : ResidueForm → List ℝ
  | .tile t => [k * max t 0]
  | .tensor a b => heat k a ++ heat k b
  | .perm a => heat k a
  | .src | .seg .. => []

/-- The moving shots introduce no extra heated registers. -/
def widths (k : ℝ) : SeedLeafForm → List ℝ
  | .known _ a | .shot _ a => heat k a
  | .tensor a b => widths k a ++ widths k b
  | .perm a => widths k a

private theorem heat_nonneg {k : ℝ} (hk : 0 ≤ k) (a : ResidueForm) :
    ∀ x ∈ heat k a, 0 ≤ x := by
  induction a with
  | tile t => simpa only [heat, List.forall_mem_singleton] using mul_nonneg hk (le_max_right t 0)
  | tensor a b ha hb => rw [heat, List.forall_mem_append]; exact ⟨ha, hb⟩
  | perm a ha => exact ha
  | src | seg => simp [heat]

theorem widths_nonneg {k : ℝ} (hk : 0 ≤ k) (a : SeedLeafForm) :
    ∀ x ∈ widths k a, 0 ≤ x := by
  induction a with
  | known _ a | shot _ a => exact heat_nonneg hk a
  | tensor a b ha hb => rw [widths, List.forall_mem_append]; exact ⟨ha, hb⟩
  | perm a ha => exact ha

end
end SectionConjecture.LogBound.LeafTemplates
