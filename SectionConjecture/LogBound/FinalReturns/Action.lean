import SectionConjecture.LogBound.MarkedWires.Projection
import SectionConjecture.LogBound.RegisterMatch.Labels
import SectionConjecture.LogBound.RegisterMatch.Others

/-!
# Apply one residual move to both lists

Lemma 21.5 (`lem:fixD`). The prescribed operation
uses one automorphism of the output and one additive map
from N to the output. The unrestricted input on the left
contains the complete moving and equation registers.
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
    (m : JointFlags.Move (r.registers s ν))

/-- The joint action in the original coordinates. -/
def applyBoth : AddAut (Register Z K) :=
  (r.shared s ν).joint m.act

/-- The exclusive coordinates of the first register stay put. -/
theorem explicit (u : Register Z K) :
    applyBoth r s ν m u = (((u.1.1, m.act u.1.2), m.act u.2) : Register Z K) := by
  refine Prod.ext ?_ rfl
  exact r.shared_apply s ν m.act u.1

/-- Either scalar column experiences the same change. -/
theorem on_side (u : Register Z K) (j : Bool) :
    side (applyBoth r s ν m u) j = m.act (side u j) := by
  rw [explicit]
  cases j <;> rfl

/-- The moving input stays put even outside its central restriction. -/
theorem on_moving (u : Register Z K) :
    Layout.moving (applyBoth r s ν m u) = Layout.moving u := by
  rw [explicit]
  rfl

/-- The duplicate polynomial inputs stay put. -/
theorem on_duplicate (u : Register Z K) :
    duplicate (applyBoth r s ν m u) = duplicate u := by
  rw [explicit]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Both copies of each scalar input stay put. -/
theorem on_scalars (u : Register Z K) :
    b.scalars (applyBoth r s ν m u) = b.scalars u := by
  funext i
  rw [Layout.scalars, Layout.scalars, Function.comp_apply, Function.comp_apply]
  cases b.slots i with
  | inl j => rw [explicit]; rfl
  | inr j =>
    rw [Sum.elim_inr, Sum.elim_inr, on_side]
    rfl

omit [Fintype I] [DecidableEq I] in
/-- On the output coordinates read the translation and the N shear. -/
theorem on_outputs (u : Register Z K) (o : S.O) :
    b.outputs (applyBoth r s ν m u) o =
      b.basis K (m.translation (side u (b.sides o)).2.2.2 +
        m.shear (side u (b.sides o)).2.2.1) := by
  unfold Layout.outputs
  rw [on_side]
  rfl

end
end SectionConjecture.LogBound.FinalReturns
