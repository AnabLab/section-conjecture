import SectionConjecture.LogBound.FinalReturns.Action

/-!
# Descend the matrix group through the two lists

Section 18 and Lemma 21.5 (`lem:fixD`). Record equality
of the transformed inputs, one matrix at a time. The
resulting subgroup is independent of the number of modes.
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

/-- One residual group element acts on both parts of every
original input. The moving part is unchanged. -/
def Matches (G : GL b.shape.Wire (Word K)) (g : (r.shared s ν).Γ M) : Prop :=
  ∀ u : Register Z K, Layout.moving (g.toAdd.val u) = Layout.moving u ∧
    b.scalarWire (g.toAdd.val u) = G.val *ᵥ b.scalarWire u

/-- Matrices that induce an element of this group form a subgroup. -/
def descending : Subgroup (GL b.shape.Wire (Word K)) where
  carrier := {G | ∃ g, Matches b r s ν M G g}
  one_mem' := by
    refine ⟨1, fun u => ⟨rfl, ?_⟩⟩
    rw [Units.val_one, one_mulVec]
    rfl
  mul_mem' := by
    rintro G H ⟨g,hg⟩ ⟨f,hf⟩
    refine ⟨g * f, fun u => ⟨((hg _).1).trans (hf u).1, ?_⟩⟩
    change b.scalarWire (g.toAdd.val (f.toAdd.val u)) = _
    exact ((hg _).2).trans (by rw [(hf _).2, mulVec_mulVec, Units.val_mul])
  inv_mem' := by
    rintro G ⟨g,hg⟩
    refine ⟨g⁻¹, fun u => ?_⟩
    obtain ⟨v,rfl⟩ := g.toAdd.val.surjective u
    change Layout.moving (g.toAdd.val.symm (g.toAdd.val v)) = _ ∧
      b.scalarWire (g.toAdd.val.symm (g.toAdd.val v)) = _
    rw [AddEquiv.symm_apply_apply, (hg v).2, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨(hg v).1.symm, rfl⟩

/-- Test a matrix on one move using only the scalar columns. -/
theorem single (m : JointFlags.Move (r.registers s ν)) (hm : m ∈ M)
    (hG : ∀ u : Register Z K, G.val *ᵥ b.scalarWire u =
      b.scalarWire (applyBoth r s ν m u)) : G ∈ descending b r s ν M :=
  ⟨(r.shared s ν).generator M m hm,
    fun u => ⟨on_moving r s ν m u, (hG u).symm⟩⟩

end
end SectionConjecture.LogBound.FinalReturns
