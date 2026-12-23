import SectionConjecture.LogBound.Stack.Rows
import SectionConjecture.LogBound.Stack.Action
import SectionConjecture.LogBound.Pivot.Transfer

/-!
# Reading the synchronized columns

Lemma 22.2 (`lem:pivot`). Retain the values of the original and fill
variables, even when translated to the compact [S] layout.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

variable {I J Y X : Type} [Fintype X] (B : Bank X)

/-- The synchronized copy of every original port, simultaneously. -/
theorem injective (J : Type) : Function.Injective (Function.uncurry (B.pin (J := J))) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have h₁ : i = j := congrArg (fun p : B.Port J => p.2 B.anchor) h
  exact Prod.ext h₁ (congrArg Prod.fst h)

variable [Fintype J]

/-- Synchronized labels realize local and disjoint port inclusions. -/
def placement (J : Type) [Fintype J] [Nonempty J] :
    Pivot.Slots B.W.gen.portLayout (B.layout J) J where
  pick := B.pin
  inj := injective B J
  loc j t _ _ h := ⟨h, (Layout.shared (fun t : B.sites => (t : ℝ)) J).refl t (fun _ => j)⟩

/-- The full labeled matrix reads only the synchronized inputs.
No assumption on the remaining coordinates of v is needed. -/
theorem read_flat (A : I → J → Matrix X B.Leg ℂ) (v : B.Port J → ℂ) (i : I) (x : X) :
    (B.flat A *ᵥ v) (i, x) = ∑ j, (A i j *ᵥ (v ∘ B.pin j)) x := by
  let f (a : J × B.Leg) := A i a.1 x a.2 * v (B.pin a.1 a.2)
  have e : (∑ a, f a) = (B.flat A *ᵥ v) (i, x) := by
    apply Fintype.sum_of_injective _ (injective B J)
    · intro p hp
      have h : p.2 ≠ fun _ => p.2 B.anchor := by
        intro h
        exact hp ⟨(p.2 B.anchor, p.1), Prod.ext rfl h.symm⟩
      change B.flat A (i, x) p * v p = 0
      rw [Bank.flat, Matrix.of_apply, ite_eq_right h, zero_mul]
    · rintro ⟨j, p⟩
      exact congrArg (· * v (B.pin j p)) (B.flat_pin A i j x p).symm
  rw [← e, Fintype.sum_prod_type]
  rfl

/-- The value at the end of the identity wires, before the gate. -/
def leaf (s : J → ℂ) (v : B.Port J → ℂ) (j : J) : X → ℂ :=
  s j • (B.W.gen.mat *ᵥ (v ∘ B.pin j))

/-- Every block acts on the same original leaf values, with their column scores. -/
theorem read_scored (s : J → ℂ) (A : Matrix I J (Matrix X X ℂ))
    (v : B.Port J → ℂ) (i : I) (x : X) :
    (scored B s A *ᵥ v) (i, x) = act A (leaf B s v) i x := by
  rw [scored, read_flat, act, Finset.sum_apply]
  simp only [block, leaf, ← mulVec_mulVec, smul_mulVec]

/-- Restrict to any chosen sublist of columns of the full layout. -/
def sub [Nonempty J] (f : Y ↪ J) : Pivot.Slots B.W.gen.portLayout (B.layout J) Y where
  pick y := B.pin (f y)
  inj := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have e := injective B J (a₁ := (f i, x)) (a₂ := (f j, y)) h
    have ex : x = y := congrArg Prod.snd e
    exact Prod.ext (f.injective (congrArg Prod.fst e)) ex
  loc y := (placement B J).loc (f y)

end
end SectionConjecture.LogBound.Stack
