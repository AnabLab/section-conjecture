import SectionConjecture.LogBound.MarkedWires.Raw
import SectionConjecture.LogBound.ShortTranslations.Frame

/-!
# Digit tests on the original moving and scalar registers

Lemma 20.2 (`lem:nominated`) and Addendum `prop:L202`. Compare both frames on the displayed subgroup before quotienting.
-/

namespace SectionConjecture.LogBound.MarkedWires

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

variable {S : Shape} {K : Region}

open ShortTranslations
namespace Central

variable (a : Central S K h d) (s : ℕ) (ν : Request h d) (j : ℕ)

/-- Pull the condition back to the raw entries. In particular
the equation coordinates need no divisibility condition. -/
theorem mem_digit (x : a.raw) (i : Columns S.equations.α K) (y : S.short K) :
    (((x.val, i), y) : S.long K) ∈ (a.registers s ν).D j ↔
      (a.poly x ∈ deep _ (Even.cut s K.len j) ∧
        row ν K.len (a.poly x) ∈ deep _ (Even.cut s K.len (j + 1))) ∧ y = 0 := by
  rw [Registers.D]
  refine (a.present_iff s ν _ _ x i y).trans ?_
  let p : a.project.ker →+ Ranks.Block h d K.len := a.coefficients.poly
  have hp : Function.Surjective p := a.coefficients.surj
  change (a.core x i ∈ (((row ν K.len).comp p).ker ⊓
    (deep _ (Even.cut s K.len j)).comap p) ⊔
    (deep _ (Even.cut s K.len (j + 1))).comap p) ∧ y = 0 ↔ _
  rw [congruence hp ν (Even.up s K.len (show j ≤ j + 1 from Nat.le_succ j))]
  rfl

/-- The pullback of the arc digit test is exactly the displayed
test at the request. Arbitrary changes of equation variables and
any scalar change preserving zero are allowed. -/
theorem digit (a' : Central S K h d) (f : ShortTranslations.Frame h K.len) {m : ℕ}
    (hc : Agrees m ν f.c) (hj : j < s + 1)
    (hm : Even.cut s K.len (j + 1) - Even.cut s K.len j ≤ m)
    (x : a.raw) (x' : a'.raw) (he : a'.poly x' = f.act d (a.poly x))
    (i i' : Columns S.equations.α K) (y y' : S.short K) (hy : y' = 0 ↔ y = 0) :
    (((x'.val, i'), y') : S.long K) ∈ (a'.registers s (origin h d)).D j ↔
      (((x.val, i), y) : S.long K) ∈ (a.registers s ν).D j := by
  have hn : Even.cut s K.len (j + 1) ≤ K.len :=
    (Even.up s K.len hj).trans_eq (Even.last _ _)
  rw [mem_digit, mem_digit, he]
  exact and_congr (f.preimage ν hc (Even.up s K.len (Nat.le_succ j)) hn hm (a.poly x)) hy

end Central

end
end SectionConjecture.LogBound.MarkedWires
