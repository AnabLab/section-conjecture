import SectionConjecture.LogBound.PathCoordinates.Twist
import SectionConjecture.LogBound.PathCoordinates.Conjugate

/-!
# Recovery of the polynomial frame from the marked permutation

Lemma 14.1, Proposition 12.1 and Addendum Lemma `lem:affine`.
The argument first recovers the linear term and the constant.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

/-- An affine change of coordinates is determined on labels.
This proves agreement before the induced polynomial action. -/
theorem Mark.frame_eq {B : Type} [AddCommGroup B] {y : A} {y' : B}
    {a r : Mark h (2 ^ b) y} {a' r' : Mark h (2 ^ b) y'}
    (e : ∀ z, a.pull r z = a'.pull r' z) (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    a.frame r χ w = a'.frame r' χ w := by
  have hs : a.shift r = a'.shift r' := by
    simpa only [Mark.pull, Matrix.mulVec_zero, zero_add] using e 0
  have hm : matrix a.basis r.basis = matrix a'.basis r'.basis := by
    apply Units.ext
    change linear a.basis r.basis = linear a'.basis r'.basis
    apply Matrix.mulVec_injective
    funext z
    have ht := e z
    rw [Mark.pull, Mark.pull, hs] at ht
    exact add_right_cancel ht
  rw [Mark.frame, Mark.frame, hm, hs]

variable {Γ : Type} [Group Γ] {ρ : Γ →* AddMonoid.End A}
  (D : Marking.Frame h (2 ^ b) ρ)

/-- Transport both markings by a common group element. Their
affine record change, and hence the whole polynomial frame, stays
the same. -/
theorem translate (g u : Γ) (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    (conjugate D g).frame (conjugate D (g * u)) χ w =
      (reference D).frame (conjugate D u) χ w := by
  apply Mark.frame_eq
  intro z
  apply (conjugate D g).injective
  rw [Mark.point_pull, point_conjugate, point_conjugate, pull_perm, D.eval_perm, map_mul]
  rfl

/-- The neutral element fixes the entire frame. -/
theorem neutral (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    (reference D).frame (conjugate D 1) χ w =
      (reference D).frame (reference D) χ w := by
  apply Mark.frame_eq
  intro z
  apply (reference D).injective
  rw [Mark.point_pull, Mark.point_pull, point_conjugate, map_one, AddMonoid.End.one_apply]
  rfl

end
end SectionConjecture.LogBound.PathCoordinates
