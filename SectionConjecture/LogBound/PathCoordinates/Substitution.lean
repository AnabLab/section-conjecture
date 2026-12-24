import SectionConjecture.LogBound.PathCoordinates.Marks

/-!
# Composition of integral path substitutions

Lemma 14.1 and Addendum Lemma `lem:affine`. Equality of
functions on the finite fibre would not imply the identities needed here.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

open MvPolynomial

namespace Mark
variable {y : A} (a r s : Mark h n y)

/-- Composition of constants with the intervening change of
basis. This is an identity in the full module of records. -/
theorem shift_add :
    linear a.basis r.basis *ᵥ r.shift s + a.shift r = a.shift s := by
  simpa only [pull, Matrix.mulVec_zero, zero_add] using a.pull_pull r s 0

/-- Polynomial coordinates of the new path expressed in the old
coordinates, including the constant column. -/
def coords : Fin h → MvPolynomial (Fin h) (ZMod n) :=
  affine (linear a.basis r.basis) (a.shift r)

/-- Coordinates on the fibre are obtained by evaluating these
affine polynomials. -/
theorem eval_coords (z : Records h n) (i : Fin h) :
    eval z (a.coords r i) = a.pull r z i := by
  simp [coords, affine, pull, Matrix.mulVec, dotProduct]

/-- Composition holds in the polynomial ring itself. In
particular it applies before reduction to functions on points. -/
theorem coords_comp (i : Fin h) :
    aeval (r.coords s) (a.coords r i) = a.coords s i := by
  have e : aeval (r.coords s) (a.coords r i) =
      (C.mapMatrix (linear a.basis r.basis)).mulVec (r.coords s) i + C (a.shift r i) := by
    simp [coords, affine, Matrix.mulVec, dotProduct, algebraMap_eq]
  rw [e, coords, coords, affine, affine, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, ← map_mul, linear_mul, Pi.add_apply, Pi.add_apply,
    ← a.shift_add r s, Function.comp_apply, Pi.add_apply, map_add, add_assoc]
  congr 2
  exact (C.map_mulVec (linear a.basis r.basis) (r.shift s) i).symm

/-- Hence the same composition law for every polynomial,
irrespective of the degree relative to the residue characteristic. -/
theorem aeval_comp (P : MvPolynomial (Fin h) (ZMod n)) :
    aeval (r.coords s) (aeval (a.coords r) P) = aeval (a.coords s) P := by
  have e : (aeval (R := ZMod n) (r.coords s)).comp (aeval (a.coords r)) =
      aeval (R := ZMod n) (a.coords s) :=
    algHom_ext fun i => by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact a.coords_comp r s i
  exact DFunLike.congr_fun e P

end Mark

end
end SectionConjecture.LogBound.PathCoordinates
