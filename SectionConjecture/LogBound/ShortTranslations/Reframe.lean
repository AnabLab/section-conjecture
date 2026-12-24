import SectionConjecture.LogBound.ShortTranslations.Affine
import SectionConjecture.LogBound.ShortTranslations.Digits

/-!
# An invertible substitution on the entire block of polynomial digits

Addendum `lem:affine` and `prop:L202`. Both directions preserve divisibility before any restriction to a digit interval.
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b l w : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

variable (U V : Matrix (Fin h) (Fin h) R) (c : Fin h → R)

/-- The total degree cutoff is stable under all affine
substitutions, including a singular linear part. -/
theorem preserves {P : MvPolynomial (Fin h) R}
    (hp : P ∈ restrictTotalDegree (Fin h) R d) :
    aeval (affine U c) P ∈ restrictTotalDegree (Fin h) R d := by
  rw [← range_write] at hp
  obtain ⟨x, rfl⟩ := hp
  rw [write, Fintype.linearCombination_apply, map_sum, mem_restrictTotalDegree]
  refine totalDegree_finsetSum_le fun μ _ => ?_
  rw [map_smul]
  refine (totalDegree_smul_le _ _).trans ?_
  simp only [term, map_prod, map_sub, map_natCast, aeval_X]
  exact term_degree (affine_degree U c) μ

/-- The substitution on bounded-degree polynomials. -/
def action (d : ℕ) : Module.End R (restrictTotalDegree (Fin h) R d) :=
  (((aeval (R := R) (affine U c)).toLinearMap).comp
    (restrictTotalDegree (Fin h) R d).subtype).codRestrict _
      (fun P => preserves U c P.property)

variable [Finite R]

/-- On a finite coefficient ring the inverse of the linear
part suffices to give an automorphism on the truncated space. -/
def changeBasis (hinv : U * V = 1) (d : ℕ) :
    restrictTotalDegree (Fin h) R d ≃ₗ[R] restrictTotalDegree (Fin h) R d := by
  have hi : Function.Injective (action U c d) := by
    intro x y hxy
    exact Subtype.ext (injective U V c hinv (congrArg Subtype.val hxy))
  letI : Finite (restrictTotalDegree (Fin h) R d) := Finite.of_equiv _ (cardinality R h d)
  exact LinearEquiv.ofBijective _ ⟨hi, Finite.injective_iff_surjective.mp hi⟩

/-- Apply the affine substitution and the unit change on the
Tate twist in the falling factorial basis. -/
def transition (hinv : U * V = 1) (u : Rˣ) (d : ℕ) :
    (Request h d → R) ≃ₗ[R] (Request h d → R) :=
  (((basis R h d).trans (changeBasis U V c hinv d)).trans
    (LinearEquiv.smulOfUnit u)).trans (basis R h d).symm

/-- Polynomial identity before taking any coefficient or
specializing any argument. -/
theorem write_transition (hinv : U * V = 1) (u : Rˣ) (x : Request h d → R) :
    write R h d (transition U V c hinv u d x) =
      (u.val : R) • aeval (affine U c) (write R h d x) := by
  let P := (changeBasis U V c hinv d) (basis R h d x)
  exact congrArg Subtype.val
    ((basis R h d).apply_symm_apply ((LinearEquiv.smulOfUnit u) P))

end
end SectionConjecture.LogBound.ShortTranslations
