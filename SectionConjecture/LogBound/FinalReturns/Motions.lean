import SectionConjecture.LogBound.FinalReturns.Action
import SectionConjecture.LogBound.FinalReturns.Letter

/-!
# The two moves on the original registers

Section 18 and Lemma 21.5 (`lem:fixD`). Construct one
move per translation and one per sheet on the shorter list.
Extend through the actual projection in the target register.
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
open Polylogarithm
variable (v : S.Q → Word K)
    (N : Z.inputs.α → MonomialWeights S.Q) (a : S.Q →₀ ℕ) (t e : Word K)

/-- Translation of the output only. -/
def shift : JointFlags.Move (r.registers s ν) where
  translation := (b.basis K).trans ((centre d₀ v).trans (b.basis K).symm)
  shear := 0

/-- Addition from N to the output only. -/
def shear : JointFlags.Move (r.registers s ν) where
  translation := AddEquiv.refl _
  shear := (b.basis K).symm.toAddMonoidHom.comp
    (addColumn (fun k => (↑((N k).coeff a) : Word K)) a t S.D e d₀)

omit [Fintype I] [DecidableEq I] in
/-- The translation in polynomial coordinates uses the same
offset regardless of the side chosen. -/
theorem shifted (u : Register Z K) (o : S.O) :
    b.outputs (applyBoth r s ν (shift b r s ν v) u) o =
      centre d₀ v (b.outputs u o) := by
  rw [on_outputs]
  change b.basis K ((b.basis K).symm (centre d₀ v (b.outputs u o)) + 0) = _
  rw [add_zero, AddEquiv.apply_symm_apply]

omit [Fintype I] [DecidableEq I] in
/-- The sheet uses only the exponent, the common operation
and the N slot on the indicated side. -/
theorem sheared (u : Register Z K) (o : S.O) :
    b.outputs (applyBoth r s ν (shear b r s ν N a t e) u) o =
      b.outputs u o + addColumn (fun k => (↑((N k).coeff a) : Word K)) a t S.D e d₀
        (side u (b.sides o)).2.2.1 := by
  rw [on_outputs]
  let z := addColumn (fun k => (↑((N k).coeff a) : Word K)) a t S.D e d₀
    (side u (b.sides o)).2.2.1
  change b.basis K ((side u (b.sides o)).2.2.2 + (b.basis K).symm z) = _
  rw [map_add, AddEquiv.apply_symm_apply]
  rfl

end
end SectionConjecture.LogBound.FinalReturns
