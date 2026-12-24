import SectionConjecture.LogBound.MarkedWires.Display

/-!
# Recovering subgroup tests on the unsplit moving system

Section 16 (`sec:merge`), including all the kernel variables before projection.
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

namespace Central

variable (a : Central S K h d) (s : ℕ) (ν : Request h d)

/-- Unprojected registers with the polynomial hyperplane at ν. -/
abbrev registers := (a.coefficients.presentation s ν).registers

/-- Put the source and equation entries into the kernel of
the scalar projection. -/
def core (x : a.raw) (i : Columns S.equations.α K) : a.project.ker :=
  ⟨⟨((x.val, i), 0), ⟨⟨x.property, trivial⟩, trivial⟩⟩, rfl⟩

/-- The inclusion of the scalar copy uses no choice of a
polynomial lift. It sets the two exclusive blocks to zero. -/
theorem scalar (y : S.short K) :
    (a.registers s ν).f y = ((0, y) : S.long K) := by
  change ((0 : S.long K) + (0, y)) = _
  exact zero_add _

/-- Putting the two parts together on the displayed group has
the indicated literal effect on the original columns. -/
theorem include_core (x : a.raw) (i : Columns S.equations.α K) (y : S.short K) :
    (a.registers s ν).inc (a.core x i, y) = (((x.val, i), y) : S.long K) := by
  change (((x.val, i), 0) : S.long K) + (0, y) = _
  exact Prod.ext (add_zero _) (zero_add _)

/-- Every displayed test on both blocks is tested on the very
same inputs, even if the quotient has a nontrivial kernel. -/
theorem present_iff (U : AddSubgroup a.project.ker) (V : AddSubgroup (S.short K))
    (x : a.raw) (i : Columns S.equations.α K) (y : S.short K) :
    (((x.val, i), y) : S.long K) ∈ (a.registers s ν).present U V ↔
      a.core x i ∈ U ∧ y ∈ V := by
  constructor
  · rintro ⟨p, hp, he⟩
    have e := (a.registers s ν).inj (he.trans (a.include_core s ν x i y).symm)
    subst p
    exact hp
  · exact fun hx => ⟨(a.core x i, y), hx, a.include_core s ν x i y⟩

/-- The hyperplane gives evaluation in the actual digit ring. -/
theorem ph_iff (x : a.raw) (i : Columns S.equations.α K) :
    a.core x i ∈ (a.registers s ν).ph ↔ row ν K.len (a.poly x) = 0 := Iff.rfl

/-- On the arc marked at zero it is precisely the constant
coefficient that vanishes. -/
theorem ph_origin (x : a.raw) (i : Columns S.equations.α K) :
    a.core x i ∈ (a.registers s (origin h d)).ph ↔ a.poly x (origin h d) = 0 := by
  rw [ph_iff, Coefficients.row_origin]

end Central

end
end SectionConjecture.LogBound.MarkedWires
