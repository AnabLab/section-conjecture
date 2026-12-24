import SectionConjecture.LogBound.FinalReturns.Subgroup

/-!
# One descent homomorphism at every arity

Lemma 21.5 (`lem:fixD`). The full moving and scalar
readings recover the original inputs. Consequently the
residual action of a matrix is unique, independent of which
word in the monodromy generators is used.
-/

namespace SectionConjecture.LogBound.FinalReturns

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open RegisterMatch JointFlags Matrix PolynomialCopies
variable (b : Layout Z S I d₀)
variable (r : Central Z.shape K h d) (s : ℕ) (ν : Request h d)
variable (M : Set (JointFlags.Move (r.registers s ν)))
    {G H : GL b.shape.Wire (Word K)}

/-- Reading both registers uniquely specifies the group element. -/
theorem unique {g f : (r.shared s ν).Γ M}
    (hg : Matches b r s ν M G g) (hf : Matches b r s ν M G f) : g = f := by
  suffices g.toAdd = f.toAdd by exact congrArg Multiplicative.ofAdd this
  apply Subtype.ext
  apply AddEquiv.ext
  intro u
  exact b.injective K (Prod.ext (((hg u).1).trans (hf u).1.symm)
    (((hg u).2).trans (hf u).2.symm))

/-- Descend the input action before any mode space is chosen. -/
def descend : descending b r s ν M →* (r.shared s ν).Γ M where
  toFun G := Classical.choose G.property
  map_one' := by
    refine unique b r s ν M (Classical.choose_spec
      (1 : descending b r s ν M).property) ?_
    intro u
    refine ⟨rfl, ?_⟩
    change b.scalarWire u = (1 : GL b.shape.Wire (Word K)).val *ᵥ b.scalarWire u
    rw [Units.val_one, one_mulVec]
  map_mul' G H := by
    have hG := Classical.choose_spec G.property
    have hH := Classical.choose_spec H.property
    refine unique b r s ν M (Classical.choose_spec (G * H).property) ?_
    intro u
    let g := Classical.choose G.property
    let f := Classical.choose H.property
    refine ⟨((hG (f.toAdd.val u)).1).trans (hH u).1, ?_⟩
    change b.scalarWire (g.toAdd.val (f.toAdd.val u)) =
      (G.val * H.val).val *ᵥ b.scalarWire u
    exact ((hG _).2).trans (by rw [(hH _).2, mulVec_mulVec, Units.val_mul])

/-- The homomorphism realizes the given matrix at every input. -/
theorem descended (G : descending b r s ν M) :
    Matches b r s ν M G.val (descend b r s ν M G) :=
  Classical.choose_spec G.property

end
end SectionConjecture.LogBound.FinalReturns
