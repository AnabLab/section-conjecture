import SectionConjecture.LogBound.Stack.Outputs

/-!
# The direct operation on four presentations

Lemma 22.2 (`lem:pivot`) and the two filled terms in (22.1) (`eq:sign5`).
Use [S]'s tagged sum, independently of the rational row presentation.
-/

open Matrix

namespace SectionConjecture.LogBound.Output

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

open Pivot Stack Stack.Window

variable {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α}

variable (T : Window B t A C) (L : Bool → (Matrix X X ℂ)ˣ) (Z : Matrix X X ℂ)

/-- The unreduced action on the original two operand outputs. -/
def triangular : Matrix (X ⊕ X) (X ⊕ X) ℂ :=
  fromBlocks (L false).val (Z * (L true).val) 0 (L true).val

/-- Map on two independently tagged operands and two independently
tagged baselines. The image has the order used for the scored stack. -/
def direct : Matrix (Bool × X) ((X ⊕ X) ⊕ (X ⊕ X)) ℂ :=
  let D := fromBlocks ((L false).val * T.P false) 0 0 ((L true).val * T.P true)
  (fromCols (triangular L Z) D).submatrix (Equiv.boolProdEquivSum X) id

/-- Surjectivity does not require any ranks of the fill projections. -/
theorem onto : Surj (direct T L Z) := by
  have ht : Surj (triangular L Z) := Matrix.mulVec_surjective_iff_isUnit.mpr
    (isUnit_fromBlocks_zero₂₁.mpr ⟨(L false).isUnit, (L true).isUnit⟩)
  unfold direct
  apply Surj.rows _ (Equiv.boolProdEquivSum X).injective
  intro y
  obtain ⟨x, hx⟩ := ht y
  exact ⟨Sum.elim x 0, by rw [fromCols_mulVec_sumElim, hx, mulVec_zero, add_zero]⟩

/-- The direct action on arbitrary four inputs is exactly the two
output values read from the conditioned presentation. -/
theorem direct_apply (x y : X → ℂ) (f : Bool → X → ℂ) :
    direct T L Z *ᵥ Sum.elim (Sum.elim x y) (Sum.elim (f false) (f true)) =
      T.evaluate L Z x y f := by
  let D := fromBlocks ((L false).val * T.P false) 0 0 ((L true).val * T.P true)
  let u := Sum.elim (Sum.elim x y) (Sum.elim (f false) (f true))
  change (fromCols (triangular L Z) D *ᵥ u) ∘ (Equiv.boolProdEquivSum X) = _
  simp only [D, u, triangular, fromCols_mulVec_sumElim, fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, zero_mulVec, zero_add, add_zero, ← mulVec_mulVec]
  funext a
  rcases a with ⟨_|_, i⟩ <;> rfl

/-- Sum the four input presentations and take their direct image. -/
def image (p q r s : PP X) : PP (Bool × X) :=
  ((p.sum q).sum (r.sum s)).push _ (onto T L Z)

variable (p q r s : PP X)

/-- Disjoint input ports of the four original presentations. -/
abbrev bundle := (p.sum q).sum (r.sum s)

/-- Restrict a joint assignment to its two operands. -/
abbrev front := Tags.left (p.sum q) (r.sum s)

/-- Restrict a joint assignment to its two fills. -/
abbrev back := Tags.right (p.sum q) (r.sum s)

omit [Fintype X] [DecidableEq X] in
private theorem split_input (u : (X ⊕ X) ⊕ (X ⊕ X) → ℂ) :
    ∃ (x y : X → ℂ) (f : Bool → X → ℂ),
      u = Sum.elim (Sum.elim x y) (Sum.elim (f false) (f true)) := by
  refine ⟨fun i => u (.inl (.inl i)), fun i => u (.inl (.inr i)),
    fun b i => u (.inr (Equiv.boolProdEquivSum X (b, i))), ?_⟩
  funext a
  rcases a with (_|_)|(_|_) <;> rfl

/-- Solve the direct image by independent choices of the four outputs. -/
theorem image_sol (v : (bundle p q r s).portLayout.port → ℂ) (z : Bool × X → ℂ) :
    (image T L Z p q r s).Sol v z ↔
      ∃ (x y : X → ℂ) (f : Bool → X → ℂ),
        p.Sol (v ∘ front p q r s ∘ Tags.left p q) x ∧
        q.Sol (v ∘ front p q r s ∘ Tags.right p q) y ∧
        r.Sol (v ∘ back p q r s ∘ Tags.left r s) (f false) ∧
        s.Sol (v ∘ back p q r s ∘ Tags.right r s) (f true) ∧
        T.evaluate L Z x y f = z := by
  unfold image
  rw [PP.sol_push]
  constructor
  · rintro ⟨u, h, he⟩
    obtain ⟨x, y, f, rfl⟩ := split_input u
    rw [direct_apply] at he
    rw [PP.sol_sum, PP.sol_sum, PP.sol_sum] at h
    exact ⟨x, y, f, h.1.1, h.1.2, h.2.1, h.2.2, he⟩
  · rintro ⟨x, y, f, hx, hy, h₁, h₂, rfl⟩
    refine ⟨_, ?_, direct_apply T L Z x y f⟩
    rw [PP.sol_sum, PP.sol_sum, PP.sol_sum]
    exact ⟨⟨hx, hy⟩, h₁, h₂⟩

end
end SectionConjecture.LogBound.Output
