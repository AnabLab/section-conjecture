import SectionConjecture.LogBound.Stack.Action
import SectionConjecture.LogBound.Pivot.Gates

/-!
# Final gates with independent fills on the two outputs

Lemma 22.2 (`lem:pivot`), matrices H, G and D. The fill maps may be
arbitrary. In the window application they are the indicated projections.
-/

open Matrix

namespace SectionConjecture.LogBound.Stack

noncomputable section

variable {I E X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  (e : E ⊕ Bool ≃ I) (L : Bool → (Matrix X X ℂ)ˣ) (P : Bool → Matrix X X ℂ)
  (Z : Matrix X X ℂ)

omit [Fintype I] [DecidableEq I] in
/-- The two output labels are distinct even when the internal list is empty. -/
theorem distinct : e (.inr false) ≠ e (.inr true) :=
  e.injective.ne (by simp)

/-- Every internal row is fixed by the two last gates. -/
def last : (Matrix I I (Matrix X X ℂ))ˣ :=
  Pivot.gates (Sum.elim (fun _ => 1) L ∘ e.symm)

/-- Maps from the two independent, scored baseline columns. -/
def fills : Matrix I Bool (Matrix X X ℂ) :=
  of fun i => Sum.elim (fun _ => 0) (diagonal P) (e.symm i)

/-- The shear acts on the first output using the second one. -/
def mix : (Matrix I I (Matrix X X ℂ))ˣ :=
  Pivot.shear _ _ (distinct e) Z

/-- Trivial shear is the negative sign. -/
theorem mix_zero : mix e (0 : Matrix X X ℂ) = 1 := by
  apply Units.ext
  change 1 + single _ _ (0 : Matrix X X ℂ) = (1 : Matrix I I (Matrix X X ℂ))
  rw [single_zero, add_zero]

/-- Keep all intermediate block values available, prior to imposing the kernel. -/
def finish (w : I → X → ℂ) (f : Bool → X → ℂ) : I → X → ℂ :=
  act (mix e Z).val (act (last e L).val w) + act (last e L).val (act (fills e P) f)

variable (w : I → X → ℂ) (f : Bool → X → ℂ)

private theorem last_eq (a : E) : act (last e L).val w (e (.inl a)) = w (e (.inl a)) := by
  change act (diagonal _) w _ = _
  rw [act_diag]
  simp [Function.comp]

private theorem last_out (b : Bool) :
    act (last e L).val w (e (.inr b)) = (L b).val *ᵥ w (e (.inr b)) := by
  change act (diagonal _) w _ = _
  rw [act_diag]
  simp

omit [Fintype I] [DecidableEq I] [DecidableEq X] in
private theorem fills_out (b : Bool) :
    act (fills e P) f (e (.inr b)) = P b *ᵥ f b := by
  rw [← act_diag P f]
  simp [act, fills]
  rfl

/-- Conditioning uses precisely the original equation values. -/
theorem finish_eq (a : E) : finish e L P Z w f (e (.inl a)) = w (e (.inl a)) := by
  have h : act (fills e P) f (e (.inl a)) = 0 := by
    unfold act
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [fills, Matrix.of_apply, e.symm_apply_apply]
    exact Matrix.zero_mulVec (f b)
  rw [finish, Pi.add_apply, mix, act_shear, last_eq, last_eq, h]
  simp

/-- At the first output only the original second value enters through Z. -/
theorem finish_left :
    finish e L P Z w f (e (.inr false)) =
      (L false).val *ᵥ w (e (.inr false)) + Z *ᵥ ((L true).val *ᵥ w (e (.inr true))) +
      (L false).val *ᵥ (P false *ᵥ f false) := by
  rw [finish, Pi.add_apply, mix, act_shear, ite_eq_left rfl,
    last_out, last_out, last_out, fills_out]

/-- The second fill reaches only the second output, even for the positive sign. -/
theorem finish_right :
    finish e L P Z w f (e (.inr true)) =
      (L true).val *ᵥ w (e (.inr true)) + (L true).val *ᵥ (P true *ᵥ f true) := by
  rw [finish, Pi.add_apply, mix, act_shear, ite_eq_right (distinct e), add_zero,
    last_out, last_out, fills_out]

end
end SectionConjecture.LogBound.Stack
