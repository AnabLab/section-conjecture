import SectionConjecture.LogBound.Pivot.Transfer

/-!
# Realizing the rational equations in the Schanuel presentation

Lemma 22.2 (`lem:pivot`). Every solution is tested on the same synchronized
ports as in the nested expression. The gates may vary across evaluations.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation

open Schanuel.Pairing

variable {X α : Type} {M : PortLayout}

/-- One generator on the original ports for each unshifted atom. -/
structure Sources (α X : Type) (M : PortLayout) where
  mat : α → Matrix X M.port ℂ
  surj : ∀ a, Surj (mat a)

namespace Sources

variable (g : Sources α X M) (t : ℝ)

/-- The leaf before applying its score. -/
def gen (a : α) : Gen X := ⟨M, g.mat a, g.surj a⟩

/-- Evaluate one leaf, including its real score at the current scale. -/
def value (a : α × ℝ) (v : M.port → ℂ) : X → ℂ :=
  (Real.exp (a.2 / t) : ℂ) • (g.mat a.1 *ᵥ v)

/-- Reading the ports in the order of the rational presentation. -/
def values (A : Branch α) {N : PortLayout} (S : Slots M N A.L) (v : N.port → ℂ) :
    A.L → X → ℂ := fun j => g.value t (A.label j) (v ∘ S.pick j)

end Sources

/-- A positive primitive presentation with its original port placements.
The solution law tests fixed inputs, even off the synchronized coordinates. -/
structure Display (g : Sources α X M) (t : ℝ) (A : Branch α) where
  pp : PP X
  slots : Slots M pp.portLayout A.L
  sol : ∀ v z, pp.Sol v z ↔ A.Sol (g.values t A slots v) z

namespace Display

variable [Fintype X] [DecidableEq X] {g : Sources α X M} {t : ℝ} {A B : Branch α}


/-- The scalar shift in the presentation is exactly the score of the leaf. -/
def leaf (g : Sources α X M) (t : ℝ) (a : α) (s : ℝ) : Display g t (Branch.leaf a s) where
  pp := (g.gen a).pp.shift t s
  slots := Slots.single M
  sol v z := by
    erw [Branch.sol_leaf]
    unfold PP.shift
    rw [PP.sol_push]
    simp only [PP.sol_pp, dilation_mulVec, exists_eq_left']
    rfl

/-- Use the actual join presentation, retaining all leaf ports. -/
def join (D : Display g t A) (E : Display g t B) : Display g t (A.join B) where
  pp := D.pp.merge E.pp 1
  slots := Slots.append D.pp E.pp D.slots E.slots
  sol v z := by
    erw [Tags.merge, Branch.sol_join]
    simp only [D.sol, E.sol]
    rfl

/-- Use the actual pullback along the diagonal for the meet. -/
def meet (D : Display g t A) (E : Display g t B) : Display g t (A.meet B) where
  pp := D.pp.guardAlong E.pp 1
  slots := Slots.append D.pp E.pp D.slots E.slots
  sol v z := by
    erw [Tags.guard, Branch.sol_meet, D.sol, E.sol]
    rfl

/-- Joint compilation over the syntax of [S]. The scalar part is
independent of the generators and of the scale. -/
def ofTerm (g : Sources α X M) (t : ℝ) : (u : Term α) → Display g t (Branch.compile u)
  | .leaf a s => leaf g t a s
  | .sup u v => (ofTerm g t u).join (ofTerm g t v)
  | .inf u v => (ofTerm g t u).meet (ofTerm g t v)

/-- Moving all synchronized inputs gives the identity on solutions,
even if the auxiliary equations of the presentations differ. -/
theorem action (D E : Display g t A) :
    D.pp.Action E.pp 1 (D.slots.transfer E.slots) := by
  intro v z h
  have eq : g.values t A E.slots (D.slots.transfer E.slots *ᵥ v) = g.values t A D.slots v := by
    funext j
    unfold Sources.values
    rw [Slots.transfer_read]
  rw [one_mulVec, E.sol, eq]
  exact (D.sol v z).mp h

/-- An explicit cost and column operator in the sense of [S]. -/
theorem witness [Nonempty A.L] (D E : Display g t A) (ht : 0 < t) :
    ∃ R, Cost t D.pp.portLayout E.pp.portLayout R
      ((2 * max D.pp.portLayout.rad E.pp.portLayout.rad + t) * bits A.L) ∧
      D.pp.Action E.pp 1 R :=
  ⟨_, D.slots.transfer_cost E.slots ht, D.action E⟩

end Display

end
end SectionConjecture.LogBound.Pivot
