import SectionConjecture.LogBound.AffinePackets.Degree
import SectionConjecture.LogBound.Markings.Geometric

/-!
# The affine marked graph in Proposition 12.1

Use the actual arithmetic coordinates, adjoining the marked point,
basis and root of unity over the fixed field E. An additional chart
open can be imposed by nonvanishing on the sample.
-/

open IntermediateField Module SAV
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets

open Marking

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} {h N : ℕ}

/-- The unmarked affine model over E with parameters x and generic field L. -/
structure Graph (E : IntermediateField F K) (x : ι → K) (L : IntermediateField F K) where
  generators : Set K
  finite : generators.Finite
  base : Set.range x ⊆ generators
  generates : E ⊔ adjoin F generators = L

namespace Graph

variable {E : IntermediateField F K} {x : ι → K} (G : Graph E x L)
  {D : Generic A L h N} (B : D.Charts)

/-- Unmarked algebra. -/
abbrev ring := Algebra.adjoin E G.generators

instance : Algebra.FiniteType E G.ring := Algebra.FiniteType.adjoin_of_finite G.finite

/-- Marked algebra. -/
abbrev model := Algebra.adjoin E (G.generators ∪ B.entries)

instance [NeZero N] : Algebra.FiniteType E (G.model B) :=
  Algebra.FiniteType.adjoin_of_finite (G.finite.union B.finite)

/-- Projection to the parameters in the affine marked model. -/
def coord : ι → G.model B :=
  coords E x (G.base.trans Set.subset_union_left)

theorem function_field :
    (adjoin E (G.generators ∪ B.entries)).restrictScalars F = B.total := by
  rw [restrictScalars_adjoin_eq_sup, adjoin_union, ← sup_assoc, G.generates,
    Generic.Charts.total, Generic.Charts.marked, restrictScalars_adjoin_eq_sup]

include G in
theorem parameters_le : E ⊔ adjoin F (Set.range x) ≤ L :=
  (sup_le_sup le_rfl (adjoin.mono _ _ _ G.base)).trans_eq G.generates

variable [CharZero F] [IsAlgClosed K] [NeZero N]

/-- The affine packet degree accounts for every label exactly once. -/
theorem sheet_degree (hx : AlgebraicIndependent E x) :
    sheetDegree E (G.coord B) =
      (E ⊔ adjoin F (Set.range x)).relfinrank L * Nat.card D.H := by
  rw [coord, degree hx, ← B.total_degree G.parameters_le,
    ← G.function_field B, ← restrictScalars_adjoin_eq_sup]
  rfl

theorem positive (hx : AlgebraicIndependent E x)
    (hd : 0 < (E ⊔ adjoin F (Set.range x)).relfinrank L) :
    0 < sheetDegree E (G.coord B) := by
  rw [G.sheet_degree B hx]
  exact Nat.mul_pos hd Nat.card_pos

end Graph

end
end SectionConjecture.LogBound.AffinePackets
