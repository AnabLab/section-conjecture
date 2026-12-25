import SectionConjecture.LogBound.Realization.Registers

/-!
# The moving and scalar columns on one binary band

Section 16 (`sec:merge`) and §20. Use the whole moving group before presenting its central subquotient.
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

/-- The inputs to the central maps, equations, scalar inputs and
output coefficients. The second input block has the same size
as the first one. -/
structure Shape where
  source : FI
  equations : FI
  inputs : FI
  output : FI

namespace Shape

variable (S : Shape) (K : Region)

/-- All columns exclusive to the first register. The source
includes the moving block and its scalar coefficient copy. -/
def extra : FI := FI.of (S.source.α ⊕ S.equations.α)

/-- The scalar list in both registers. Its first component is
the additional constant, followed by X, N and O. -/
def shared : FI := FI.of (Unit ⊕ S.inputs.α ⊕ S.inputs.α ⊕ S.output.α)

/-- The column counts and the width bound are fixed before
the arithmetic scale and the measuring time. -/
def format (b : ℝ) : FixedList := ⟨S.extra, S.shared, b⟩

/-- The short register, with two independent input slots. -/
abbrev short := Flags.Scalar (Word K) (Columns S.inputs.α K) (Columns S.output.α K)

/-- The first register, before restricting to the displayed
subgroup or taking a quotient. -/
abbrev long := (Columns S.source.α K × Columns S.equations.α K) × S.short K

/-- Identify two consecutive blocks of labels without changing
the digit positions. -/
def combine (A B : Type) :
    (Columns A K × Columns B K) ≃+ Columns (A ⊕ B) K :=
  (RingEquiv.sumArrowEquivProdArrow A B (Word K)).symm.toAddEquiv

/-- Column coordinates of the second register. -/
def shortLabels : S.short K ≃+ Columns S.shared.α K :=
  let xo := combine K S.inputs.α S.output.α
  let xno := (AddEquiv.prodCongr (AddEquiv.refl _) xo).trans (combine K _ _)
  (AddEquiv.prodCongr (AddEquiv.funUnique Unit (Word K)).symm xno).trans (combine K _ _)

/-- Column coordinates of the first register. -/
def longLabels : S.long K ≃+ Columns (S.extra.α ⊕ S.shared.α) K :=
  (AddEquiv.prodCongr (combine K _ _) (S.shortLabels K)).trans (combine K _ _)

/-- The raw scalar inclusion has a zero first component.
It uses the same column names on both sides. -/
theorem include_eq (x : S.short K) :
    S.longLabels K (0, x) =
      Sum.elim (0 : Columns S.extra.α K) (S.shortLabels K x) := by
  funext y
  rcases y with y | y
  · change combine K S.source.α S.equations.α 0 y = _
    rw [map_zero]
    rfl
  · rfl

end Shape

end
end SectionConjecture.LogBound.MarkedWires
