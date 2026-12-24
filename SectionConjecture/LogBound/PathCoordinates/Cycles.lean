import SectionConjecture.LogBound.Markings.Action
import SectionConjecture.LogBound.FlagChanges.Offset
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Change of the integral cycle marking

Lemma `lem:pathdivision`. Work directly on the torsion basis
of Proposition 12.1 over an arbitrary finite level.
-/

namespace SectionConjecture.LogBound.PathCoordinates

noncomputable section

open Marking ShortTranslations
open scoped Matrix

variable {h n b d : ℕ} {A : Type} [AddCommGroup A]

variable (a b : Marking.Basis h n A)

/-- Coordinates in the first cycle basis of a column in the second. -/
def cycles : Records h n →+ Records h n where
  toFun x := (a.onto (b.map x) (b.annihilate x)).choose
  map_zero' := a.inj (by
    rw [(a.onto _ (b.annihilate 0)).choose_spec, map_zero, map_zero])
  map_add' x y := a.inj (by
    rw [(a.onto _ (b.annihilate (x + y))).choose_spec, map_add, map_add,
      (a.onto _ (b.annihilate x)).choose_spec, (a.onto _ (b.annihilate y)).choose_spec])

/-- The columns give the same torsion point. -/
theorem cycles_map (x : Records h n) : a.map (cycles a b x) = b.map x :=
  (a.onto (b.map x) (b.annihilate x)).choose_spec

/-- The matrix acts on columns, without transposing. -/
def linear : Matrix (Fin h) (Fin h) (ZMod n) :=
  LinearMap.toMatrix' ((cycles a b).toZModLinearMap n)

/-- Evaluation of the linear part in the original basis. -/
theorem linear_map (x : Records h n) : a.map (linear a b *ᵥ x) = b.map x := by
  rw [linear, LinearMap.toMatrix'_mulVec]
  exact cycles_map a b x

/-- Composition holds over the full ring, even in the presence
of zero divisors. -/
theorem linear_mul (c : Marking.Basis h n A) : linear a b * linear b c = linear a c := by
  apply Matrix.mulVec_injective
  funext x
  apply a.inj
  rw [← Matrix.mulVec_mulVec, linear_map, linear_map, linear_map]

/-- No change of cycles yields the identity. -/
theorem linear_self : linear a a = 1 := by
  apply Matrix.mulVec_injective
  funext x
  apply a.inj
  rw [linear_map, Matrix.one_mulVec]

/-- The unit changing from the second basis to the first. -/
def matrix : (Matrix (Fin h) (Fin h) (ZMod n))ˣ where
  val := linear a b
  inv := linear b a
  val_inv := (linear_mul a b a).trans (linear_self a)
  inv_val := (linear_mul b a b).trans (linear_self b)

end
end SectionConjecture.LogBound.PathCoordinates
