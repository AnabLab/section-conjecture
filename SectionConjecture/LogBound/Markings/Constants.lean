import Mathlib.FieldTheory.Relrank
import OAI.NumberTheory.Transcendence.Shared.LinearDisjoint
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Passing to the constants in Proposition 12.1 (`prop:two`)

Adjoining the independent parameters to both sides of an algebraic
extension preserves its degree. We first prove this without any
finiteness assumption on the upper constants, then deduce their
finiteness from that of the marked field over the parameter field.
-/

open IntermediateField Module Set

namespace SectionConjecture.LogBound.Marking.Constants

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {E C J : IntermediateField F K} {x : ι → K}

/-- Relative degree of an adjoin in the fixed ambient field. -/
theorem degree_adjoin (E : IntermediateField F K) (s : Set K) :
    E.relfinrank (E ⊔ adjoin F s) = finrank E (adjoin E s) := by
  rw [relfinrank_eq_finrank_of_le le_sup_left]
  suffices extendScalars (show E ≤ E ⊔ adjoin F s from le_sup_left) = adjoin E s by
    rw [this]
  apply restrictScalars_injective F
  rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup]

/-- Independent parameters preserve the degree of the constants. -/
theorem parameters [Algebra.IsAlgebraic F C] (h : E ≤ C)
    (hx : AlgebraicIndependent F x) :
    (E ⊔ adjoin F (range x)).relfinrank (C ⊔ adjoin F (range x)) = E.relfinrank C := by
  let A := extendScalars h
  let B := adjoin E (range x)
  let : Algebra.IsAlgebraic F A := inferInstanceAs (Algebra.IsAlgebraic F C)
  let : Algebra.IsAlgebraic E A := Algebra.IsAlgebraic.tower_top (K := F) E
  have hi : A.LinearDisjoint B := .of_polynomial (hx.extendScalars C)
  have he := congrArg Cardinal.toNat hi.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hd := degree_adjoin (B.restrictScalars F) (C : Set K)
  rw [adjoin_self] at hd
  have hh : B.restrictScalars F = E ⊔ adjoin F (range x) :=
    restrictScalars_adjoin_eq_sup F E _
  have hc : B.restrictScalars F ⊔ C = C ⊔ adjoin F (range x) := by
    rw [hh, sup_comm _ C, ← sup_assoc, sup_eq_left.mpr h]
  rw [← hh, ← hc, hd, relfinrank_eq_finrank_of_le h]
  exact he

/-- Relative constants of the marked field inside the given ambient field. -/
def field (J : IntermediateField F K) : IntermediateField F K := J ⊓ algebraicClosure F K

instance (J : IntermediateField F K) : Algebra.IsAlgebraic F (field J) :=
  ⟨fun z => IntermediateField.isAlgebraic_iff.mpr
    (mem_algebraicClosure_iff.mp z.property.2)⟩

theorem contains [Algebra.IsAlgebraic F E] (h : E ≤ J) : E ≤ field J := by
  intro z hz
  exact ⟨h hz, mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_iff.mp
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (⟨z, hz⟩ : E)))⟩

/-- All elements of J algebraic over its new constants are already constant. -/
theorem closed {z : K} (hz : z ∈ J) (ha : IsAlgebraic (field J) z) : z ∈ field J :=
  ⟨hz, mem_algebraicClosure_iff.mpr (ha.restrictScalars F)⟩

/-- The degree identity before changing the absolute ground field to ℚ. -/
theorem factor [Algebra.IsAlgebraic F E] (hx : AlgebraicIndependent F x)
    (hle : E ⊔ adjoin F (range x) ≤ J) :
    finrank F (field J) * (field J ⊔ adjoin F (range x)).relfinrank J =
      finrank F E * (E ⊔ adjoin F (range x)).relfinrank J := by
  have h := contains (le_sup_left.trans hle)
  have he := parameters h hx
  have h₂ : field J ⊔ adjoin F (range x) ≤ J :=
    sup_le inf_le_left (le_sup_right.trans hle)
  rw [← finrank_bot_mul_relfinrank h, ← he, mul_assoc, relfinrank_mul_relfinrank
    (sup_le_sup h le_rfl) h₂]

theorem finite [FiniteDimensional F E] (hx : AlgebraicIndependent F x)
    (hle : E ⊔ adjoin F (range x) ≤ J)
    (hdeg : 0 < (E ⊔ adjoin F (range x)).relfinrank J) :
    FiniteDimensional F (field J) ∧
      0 < (field J ⊔ adjoin F (range x)).relfinrank J := by
  have hp := Nat.mul_pos (Module.finrank_pos (R := F) (M := E)) hdeg
  rw [← factor hx hle] at hp
  refine ⟨Module.finite_of_finrank_pos ?_, ?_⟩ <;>
    exact Nat.pos_of_ne_zero (by intro he; simp [he] at hp)

end
end SectionConjecture.LogBound.Marking.Constants
