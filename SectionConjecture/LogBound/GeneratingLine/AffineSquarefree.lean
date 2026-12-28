import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Squarefree.Basic

/-!
Affine changes of the coefficient variables for the generating line in #2721 and #3672.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MvPolynomial

/-- Invertible affine substitution preserves squarefreeness. Apply the inverse
substitution to a square divisor and transport the resulting unit back. -/
theorem affine_squarefree {L ι : Type} [Field L] (g : MvPolynomial ι L)
    (h : Squarefree g) (a : ι → L) (b : L) (hb : b ≠ 0) :
    Squarefree (bind₁ (fun i => C (a i) + C b * X i) g) := by
  let f : ι → MvPolynomial ι L := fun i => C (a i) + C b * X i
  let k : ι → MvPolynomial ι L := fun i => C b⁻¹ * (X i - C (a i))
  have left (p : MvPolynomial ι L) : bind₁ k (bind₁ f p) = p := by
    have he : (fun i => bind₁ k (f i)) = X := by
      funext i
      simp only [f, map_add, map_mul, bind₁_C_right, bind₁_X_right, k]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul, add_sub_cancel]
    rw [bind₁_bind₁, he, bind₁_X_left, AlgHom.id_apply]
  have right (p : MvPolynomial ι L) : bind₁ f (bind₁ k p) = p := by
    have he : (fun i => bind₁ f (k i)) = X := by
      funext i
      simp only [k, map_sub, map_mul, bind₁_C_right, bind₁_X_right, f]
      rw [add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul]
    rw [bind₁_bind₁, he, bind₁_X_left, AlgHom.id_apply]
  intro p hp
  change p * p ∣ bind₁ f g at hp
  have hd := _root_.map_dvd (bind₁ k) hp
  rw [map_mul, left] at hd
  exact right p ▸ (h _ hd).map (bind₁ f)

/-- Coefficient transport followed by substitution, as one evaluation. -/
theorem bind_map {K L ι : Type} [Field K] [Field L] (f : K →+* L) (g : MvPolynomial ι K)
    (z : ι → MvPolynomial ι L) :
    bind₁ z (MvPolynomial.map f g) = MvPolynomial.eval₂ (C.comp f) z g :=
  MvPolynomial.eval₂_map f z C g

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
