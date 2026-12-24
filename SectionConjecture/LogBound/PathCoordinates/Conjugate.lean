import SectionConjecture.LogBound.PathCoordinates.Marks
import SectionConjecture.LogBound.Markings.Labels

/-!
# The affine permutation of the entire division fibre

Proposition 12.1 and Lemma 14.1. The new path and cycle basis
are transported by the same group element.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

variable {Γ : Type} [Group Γ] {ρ : Γ →* AddMonoid.End A}
  (D : Marking.Frame h n ρ)

/-- The reference path coordinates used to label the
component in Proposition 12.1. -/
def reference : Mark h n (n • D.r) := ⟨D.r, rfl, D.b⟩

/-- The action on the ambient abelian group as an equivalence. -/
def action (ρ : Γ →* AddMonoid.End A) (g : Γ) : AddAut A where
  toFun := ρ g
  invFun := ρ g⁻¹
  map_add' := map_add _
  left_inv x := by
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]
  right_inv x := by
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, AddMonoid.End.one_apply]

/-- The conjugate root and conjugate cycles over the same
undivided point. -/
def conjugate (g : Γ) : Mark h n (n • D.r) where
  root := ρ g D.r
  projects := (map_nsmul (ρ g) n D.r).symm.trans (D.fixed g)
  basis := D.b.image (ρ g) (action ρ g).injective fun x hx =>
    ⟨(action ρ g).symm x, by rw [← map_nsmul, hx, map_zero], (action ρ g).apply_symm_apply x⟩

/-- The translation and the linear part both come from the
original action on the marked division points. -/
theorem point_conjugate (g : Γ) (z : Records h n) :
    (conjugate D g).point z = ρ g (D.atRecord z) :=
  (map_sub (ρ g) D.r (D.b.map z)).symm

/-- The affine map of labels in the new coordinates is exactly
the permutation used to define the finite group of markings. -/
theorem pull_perm (g : Γ) (z : Records h n) :
    (reference D).pull (conjugate D g) z = D.perm g z := by
  apply (reference D).injective
  rw [Mark.point_pull, point_conjugate]
  exact (D.eval_perm g z).symm

end
end SectionConjecture.LogBound.PathCoordinates
