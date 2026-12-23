import SectionConjecture.LogBound.Pivot.Columns
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term

/-!
# Equations for the two lattice operations

Lemma 22.2 (`lem:pivot`), scalar part. The equations and the output can
be prescribed independently for every expression in shifted leaves.
-/

open Matrix

namespace SectionConjecture.LogBound.Pivot

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel.Pairing

variable {α : Type}

/-- The scalar presentation of one term in Lemma 22.2.
The leaf set counts occurrences, even for coincident labels and shifts. -/
structure Branch (α : Type) where
  L : Type
  E : Type
  [finL : Fintype L]
  [finE : Fintype E]
  [eqE : DecidableEq E]
  label : L → α × ℝ
  C : Matrix E L ℚ
  out : L → ℚ
  prescribe : ∀ (v : E → ℚ) (b : ℚ), ∃ x : L → ℚ, C *ᵥ x = v ∧ out ⬝ᵥ x = b

attribute [instance] Branch.finL Branch.finE Branch.eqE

namespace Branch

/-- One variable with no equations and the identity output. -/
def leaf (a : α) (s : ℝ) : Branch α where
  L := Unit
  E := Empty
  label := fun _ => (a, s)
  C := 0
  out := fun _ => 1
  prescribe v b := ⟨fun _ => b, funext (fun i => nomatch i), by simp [dotProduct]⟩

variable (A B : Branch α)

/-- Both families of internal equations act on disjoint sets of variables. -/
def both : Matrix (A.E ⊕ B.E) (A.L ⊕ B.L) ℚ := fromBlocks A.C 0 0 B.C

private theorem both_apply (v : A.E ⊕ B.E → ℚ) (x : A.L → ℚ) (y : B.L → ℚ)
    (hx : A.C *ᵥ x = v ∘ Sum.inl) (hy : B.C *ᵥ y = v ∘ Sum.inr) :
    A.both B *ᵥ Sum.elim x y = v := by
  simp only [both, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hx, hy,
    zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl_inr]

private theorem dot_elim {I J : Type} [Fintype I] [Fintype J]
    (a x : I → ℚ) (b y : J → ℚ) :
    Sum.elim a b ⬝ᵥ Sum.elim x y = a ⬝ᵥ x + b ⬝ᵥ y := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

/-- Join keeps the equations and adds the two outputs. -/
def join : Branch α where
  L := A.L ⊕ B.L
  E := A.E ⊕ B.E
  label := Sum.elim A.label B.label
  C := A.both B
  out := Sum.elim A.out B.out
  prescribe v b := by
    obtain ⟨x, hx, ex⟩ := A.prescribe (v ∘ Sum.inl) b
    obtain ⟨y, hy, ey⟩ := B.prescribe (v ∘ Sum.inr) 0
    exact ⟨Sum.elim x y, A.both_apply B v x y hx hy, by rw [dot_elim, ex, ey, add_zero]⟩

/-- Meet adds the difference equation and keeps the first output. -/
def meet : Branch α where
  L := A.L ⊕ B.L
  E := Option (A.E ⊕ B.E)
  label := Sum.elim A.label B.label
  C := of fun i => i.elim (Sum.elim A.out (-B.out)) (A.both B)
  out := Sum.elim A.out 0
  prescribe v b := by
    let w := v ∘ some
    obtain ⟨x, hx, ex⟩ := A.prescribe (w ∘ Sum.inl) b
    obtain ⟨y, hy, ey⟩ := B.prescribe (w ∘ Sum.inr) (b - v none)
    refine ⟨Sum.elim x y, ?_, by rw [dot_elim, ex, zero_dotProduct, add_zero]⟩
    funext i
    cases i with
    | none =>
      change Sum.elim A.out (-B.out) ⬝ᵥ Sum.elim x y = v none
      rw [dot_elim, neg_dotProduct, ex, ey, ← sub_eq_add_neg, sub_sub_cancel]
    | some i => exact congrFun (A.both_apply B w x y hx hy) i

/-- Compile the shifted atoms of the Schanuel presentation once, over ℚ. -/
def compile : Term α → Branch α
  | .leaf a s => leaf a s
  | .sup u v => (compile u).join (compile v)
  | .inf u v => (compile u).meet (compile v)

end Branch

end
end SectionConjecture.LogBound.Pivot
