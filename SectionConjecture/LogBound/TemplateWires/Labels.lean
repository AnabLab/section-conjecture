import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateLaws
import OAI.NumberTheory.Transcendence.Schanuel.GHZ.System

/-!
# The same permutation on both doubled registers

Addendum, Lemma 22.1 (W3) and the uniformity assertion.
Identify the additive shear of [A] with the binary shear of
[S] on the actual labels, before any choice of local prices.
-/

namespace SectionConjecture.LogBound.TemplateWires

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice

variable {ι : Type} {a t : ℝ}

variable {I : Type} (c : GHZ.Config I)

/-- The elementary abelian group of a binary temperature register. -/
@[instance_reducible] def bits : AddCommGroup I := by
  letI : Add I := ⟨c.xor⟩
  letI : Zero I := ⟨c.encode.symm fun _ => false⟩
  letI : Neg I := ⟨id⟩
  exact {
    add := c.xor
    zero := c.encode.symm fun _ => false
    neg := id
    sub := c.xor
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc x y z := by
      change c.xor (c.xor x y) z = c.xor x (c.xor y z)
      apply c.encode.injective
      funext i
      simp
    add_comm := c.xor_comm
    zero_add x := by
      change c.xor (c.encode.symm fun _ => false) x = x
      apply c.encode.injective
      funext i
      simp
    add_zero x := by
      change c.xor x (c.encode.symm fun _ => false) = x
      apply c.encode.injective
      funext i
      simp
    neg_add_cancel x := by
      change c.xor x x = c.encode.symm fun _ => false
      apply c.encode.injective
      funext i
      simp
    sub_eq_add_neg _ _ := rfl }

/-- The two shear gates have the identical permutation matrix. -/
theorem agreement : FlagTests.skew (bits c) = c.shear := by
  ext i <;> rfl

end
end SectionConjecture.LogBound.TemplateWires
