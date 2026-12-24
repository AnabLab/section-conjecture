import SectionConjecture.LogBound.FlagChanges.Aligned
import SectionConjecture.LogBound.FlagChanges.Interval
import SectionConjecture.LogBound.MarkedWires.Raw

/-!
# Agreement of four flags from one affine change on the block

Section 21.7 (`sec:fivechecks`). The displacement is required only to the width of each interval.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations

variable {S : Shape} {K : Region}
variable {m s : ℕ} {ν : Request h d} {a a' : Central S K h d}

/-- A change of registers taking the polynomial block to the arc
by the prescribed affine map aligns all four reference flags. -/
theorem aligned (g : Change (a.registers s ν) (a'.registers s (origin h d)))
    (f : ShortTranslations.Frame h K.len) (hc : Agrees m ν f.c)
    (he : ∀ x, a'.coefficients.poly (g.middle x) = f.act d (a.coefficients.poly x))
    (hw : ∀ j : ℕ, j ≤ s → Even.cut s K.len (j+1) - Even.cut s K.len j ≤ m) :
    Aligned g := by
  let p : (a.registers s ν).Q →+ Ranks.Block h d K.len := a.coefficients.poly
  let q : (a'.registers s (origin h d)).Q →+ Ranks.Block h d K.len := a'.coefficients.poly
  have hpq : ∀ x, q (g.middle x) = f.act d (p x) := he
  refine ⟨rfl, fun j _ => g.present (divisible hpq (Even.cut s K.len j)) (Carries.bot _), ?_⟩
  intro j hj
  have hu : Even.cut s K.len (j+1) ≤ K.len :=
    (Even.up s K.len (Nat.succ_le_succ hj)).trans_eq (Even.last _ _)
  exact g.present (slice_change (p := p) (q := q)
    a.coefficients.surj a'.coefficients.surj hpq hc
    (Even.up s K.len (Nat.le_succ j)) hu (hw j hj)) (Carries.bot _)

end
end SectionConjecture.LogBound.FlagChanges
