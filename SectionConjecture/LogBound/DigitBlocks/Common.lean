import SectionConjecture.LogBound.DigitBlocks.Kernels
import SectionConjecture.LogBound.Ranks.Pair

/-!
# The common subgroup calculation

Sections 16–17. The displayed subgroups are in the original register
at each index. Projection to a digit interval is a consequence of
these formulas, even if that projection has a nontrivial kernel.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

variable {A : ℕ → Type} [∀ j, AddCommGroup (A j)] {a : Readings h d (Restrictions A)}

/-- Match the groups named in a reading with a coefficient presentation.
No assumption about a digit map occurs here. -/
structure Presents (a : Readings h d (Restrictions A)) where
  p : ∀ k, Display (A k) h d a.s
  U : ∀ j k, a.U j k = (p k).U j
  D : ∀ j ν k, a.D j ν k = (p k).D j ν
  pc : ∀ k, a.pc k = (p k).pc
  pcC : ∀ k, a.pcC k = (p k).pcC
  plus : ∀ k, a.plus k = (p k).plus

namespace Presents

variable (r : Presents a)

/-- A single map on the raw subgroup at k suffices for *all* requests. -/
theorem block {j : ℕ} (hj : j < a.s + 1) (k : ℕ) :
    ∃ f : a.U j k →+ Block h d ((r.p k).width j),
      f.ker.map (a.U j k).subtype = a.U (j+1) k ∧
      ∀ ν, ((test ν ((r.p k).width j)).comap f).map (a.U j k).subtype = a.D j ν k := by
  rw [r.U, r.U]
  exact ⟨((r.p k).digits hj).hom, (r.p k).next hj,
    fun ν => ((r.p k).evaluate hj ν).trans (r.D j ν k).symm⟩

def interval {j : ℕ} (hj : j < a.s + 1) : Interval a j where
  width k := (r.p k).width j
  digit k := (r.block hj k).choose
  next k := (r.block hj k).choose_spec.1
  evaluate ν k := (r.block hj k).choose_spec.2 ν

/-- The two constant-coordinate identities and all interval tests
are independent of the evaluation of the lengths. -/
def common {l : Filter ℕ} (pair : Pair a.m) (hot : Hot l a.m) : CommonData l a where
  pair := pair
  hot := hot
  inter := by
    intro k
    rw [Pi.inf_apply, r.U, r.pcC, r.pc]
    exact (r.p k).inter
  join := by
    intro k
    rw [Pi.sup_apply, r.U, r.pcC, r.plus]
    exact (r.p k).join
  interval _ hj := r.interval hj

end Presents

end

end SectionConjecture.LogBound.DigitBlocks
