import SectionConjecture.LogBound.ValuedPivot.Transfer

/-!
# Solve the rational equations with valued scores

Lemma 22.2 (`lem:pivot`), receiving place. A shift is a valued
dilation. The joins and meets use the original simultaneous
equations and keep the leaf labels. Transfers send solutions
to solutions with a cost independent of the register dimension.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Pairing Filter

variable [HasFullValueGroup]

variable {X α : Type} {M : PortLayout}

namespace Sources

variable (g : Sources α X M) (t : ℝ)

/-- Evaluate one leaf, including its real score at the current scale. -/
def valueₚ (a : α × ℝ) (v : M.port → ℂ) : X → ℂ :=
  HasFullValueGroup.exp (a.2 / t) • (g.mat a.1 *ᵥ v)

/-- Reading the ports in the order of the rational presentation. -/
def valuesₚ (A : Branch α) {N : PortLayout} (S : Slots M N A.L) (v : N.port → ℂ) :
    A.L → X → ℂ := fun j => g.valueₚ t (A.label j) (v ∘ S.pick j)

end Sources

/-- A positive primitive presentation with its original port placements.
The solution law tests fixed inputs, even off the synchronized coordinates. -/
structure ValuedDisplay (g : Sources α X M) (t : ℝ) (A : Branch α) where
  pp : PP X
  slots : Slots M pp.portLayout A.L
  sol : ∀ v z, pp.Sol v z ↔ A.Sol (g.valuesₚ t A slots v) z

namespace ValuedDisplay

variable [Fintype X] [DecidableEq X] {g : Sources α X M} {t : ℝ} {A B : Branch α}

/-- The scalar shift in the presentation is exactly the score of the leaf. -/
def leaf (g : Sources α X M) (t : ℝ) (a : α) (s : ℝ) : ValuedDisplay g t (Branch.leaf a s) where
  pp := (g.gen a).pp.shiftₚ t s
  slots := Slots.single M
  sol v z := by
    erw [Branch.sol_leaf]
    unfold PP.shiftₚ
    rw [PP.sol_push]
    simp only [PP.sol_pp, dilation_mulVecₚ, exists_eq_left']
    rfl

/-- Use the actual join presentation, retaining all leaf ports. -/
def join (D : ValuedDisplay g t A) (E : ValuedDisplay g t B) : ValuedDisplay g t (A.join B) where
  pp := D.pp.merge E.pp 1
  slots := Slots.append D.pp E.pp D.slots E.slots
  sol v z := by
    erw [Tags.merge, Branch.sol_join]
    simp only [D.sol, E.sol]
    rfl

/-- Use the actual pullback along the diagonal for the meet. -/
def meet (D : ValuedDisplay g t A) (E : ValuedDisplay g t B) : ValuedDisplay g t (A.meet B) where
  pp := D.pp.guardAlong E.pp 1
  slots := Slots.append D.pp E.pp D.slots E.slots
  sol v z := by
    erw [Tags.guard, Branch.sol_meet, D.sol, E.sol]
    rfl

/-- Joint compilation over the syntax of [S]. The scalar part is
independent of the generators and of the scale. -/
def ofTerm (g : Sources α X M) (t : ℝ) : (u : Term α) → ValuedDisplay g t (Branch.compile u)
  | .leaf a s => leaf g t a s
  | .sup u v => (ofTerm g t u).join (ofTerm g t v)
  | .inf u v => (ofTerm g t u).meet (ofTerm g t v)

/-- Moving all synchronized inputs gives the identity on solutions,
even if the auxiliary equations of the presentations differ. -/
theorem action (D E : ValuedDisplay g t A) :
    D.pp.Action E.pp 1 (D.slots.transfer E.slots) := by
  intro v z h
  have eq : g.valuesₚ t A E.slots (D.slots.transfer E.slots *ᵥ v) = g.valuesₚ t A D.slots v := by
    funext j
    unfold Sources.valuesₚ
    rw [Slots.transfer_read]
  rw [one_mulVec, E.sol, eq]
  exact (D.sol v z).mp h

/-- An explicit cost and column operator in the sense of [S]. -/
theorem witness [Nonempty A.L] (D E : ValuedDisplay g t A) (ht : 0 < t) :
    ∃ R, ValuedColumnCost t D.pp.portLayout E.pp.portLayout R
      ((2 * max D.pp.portLayout.rad E.pp.portLayout.rad + t) * bits A.L) ∧
      D.pp.Action E.pp 1 R :=
  ⟨_, D.slots.transfer_costₚ E.slots ht, D.action E⟩

end ValuedDisplay

end
end SectionConjecture.LogBound.Pivot
