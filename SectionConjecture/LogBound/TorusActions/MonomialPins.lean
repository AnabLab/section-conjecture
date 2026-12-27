import SectionConjecture.LogBound.ShortTranslations.Monomials
import SectionConjecture.LogBound.TorusActions.Copies

/-!
# Ordinary monomials and the copies of the scalar coefficient input

For #2720, trmark 7–31 and Addendum Proposition L202. Index one copy by
the prescribed variables, then use the same identification independently
on every copy. The comparison is in the formal polynomial ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PolyAction PadicSchanuel.Polylogarithm
open scoped Matrix

namespace PathCoordinates.Mark

/-- The origin and the basis records suffice to recognize the path
substitution. Only affine coordinates are tested on points here. -/
theorem coords_of_points {A : Type} [AddCommGroup A] {h n : ℕ} {y : A}
    (a b : Mark h n y) (M : Matrix (Fin h) (Fin h) (ZMod n)) (c : Fin h → ZMod n)
    (base : a.point c = b.point 0)
    (basis : ∀ i : Fin h, a.point (M *ᵥ Pi.single i 1 + c) = b.point (Pi.single i 1)) :
    ShortTranslations.affine M c = a.coords b := by
  have hs : c = a.shift b := by
    have eq := a.injective (base.trans (a.point_pull b 0).symm)
    simpa only [pull, Matrix.mulVec_zero, zero_add] using eq
  have hm : M = linear a.basis b.basis := by
    ext j i
    have eq := a.injective ((basis i).trans (a.point_pull b _).symm)
    rw [pull, hs, add_left_inj, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at eq
    exact congrFun eq j
  rw [hm, hs]
  rfl

end PathCoordinates.Mark

namespace TorusActions
open MvPolynomial
open ShortTranslations
open scoped Matrix

variable {I : Type} {h n : ℕ} (s : Shape) (e : s.Y ≃ Fin h)

/-- Renaming variables preserves the degree of each polynomial input index. -/
def monCongr {U V : Type} (f : U ≃ V) (d : ℕ) : Mon U d ≃ Mon V d where
  toFun μ := ⟨μ.val.mapDomain f, by rw [Finsupp.degree_mapDomain]; exact μ.le⟩
  invFun ν := ⟨ν.val.mapDomain f.symm, by rw [Finsupp.degree_mapDomain]; exact ν.le⟩
  left_inv μ := Mon.ext (by ext i; simp)
  right_inv ν := Mon.ext (by ext i; simp)

/-- Index the scalar pins by the ordinary requests in path order. -/
def pinIndex : Request h s.d ≃ s.Pin :=
  ((indices h s.d).trans Mon.equivSubtype.symm).trans (monCongr e.symm s.d)

/-- Returning to path order recovers the original exponent exactly. -/
theorem pinIndex_exp (μ : Request h s.d) :
    (pinIndex s e μ).val.mapDomain e = Finsupp.equivFunOnFinite.symm μ.exp := by
  change ((Finsupp.equivFunOnFinite.symm μ.exp).mapDomain e.symm).mapDomain e = _
  ext i
  simp

/-- Keep each multiplicity index separate in the duplicate register. -/
def pinCopies (I : Type) : I × Request h s.d ≃ I × s.Pin :=
  Equiv.prodCongr (Equiv.refl I) (pinIndex s e)

/-- The scalar input and the jet block encode the same formal polynomial,
including over a finite coefficient ring. -/
theorem read_part (x : I × Request h s.d → ZMod n) (i : I) :
    read s e (part s (pinCopies s e I) x i) =
      (ordinary (ZMod n) h s.d (fun μ => x (i, μ)) : MvPolynomial (Fin h) (ZMod n)) := by
  rw [read, fromCoeffs_apply, map_sum, ordinary_apply]
  symm
  refine Fintype.sum_equiv (pinIndex s e) _ _ fun μ => ?_
  have eq : part s (pinCopies s e I) x i (pinIndex s e μ) = x (i, μ) := by
    change x (i, (pinIndex s e).symm (pinIndex s e μ)) = _
    rw [Equiv.symm_apply_apply]
  rw [rename_monomial, pinIndex_exp, eq, smul_monomial, smul_eq_mul, mul_one]

variable {K : Type} [Field K] [NeZero n] {y : s.Q → Kˣ} (a b : Endpoint n y)

include e in
/-- Reading the same ordinary action on every coefficient copy and
inserting the common twist gives the actual scalar change. -/
theorem copies_of_blocks (M : Matrix (Request h s.d) (Request h s.d) (ZMod n))
    (law : ∀ v : Request h s.d → ZMod n,
      (ordinary (ZMod n) h s.d (M *ᵥ v) : MvPolynomial (Fin h) (ZMod n)) =
        aeval ((Endpoint.onPath s e a).coords (Endpoint.onPath s e b))
          (ordinary (ZMod n) h s.d v : MvPolynomial (Fin h) (ZMod n)))
    (x z : I × Request h s.d → ZMod n)
    (blocks : ∀ i, (fun j => z (i, j)) = M *ᵥ (fun j => x (i, j))) :
    copies s (pinCopies s e I) a b x = (a.ratio b).val ^ s.D • z := by
  apply determines s (pinCopies s e I) e a b
  intro i
  rw [read_part, read_part]
  have eq : (fun j => ((a.ratio b).val ^ s.D • z) (i, j)) =
      (a.ratio b).val ^ s.D • (M *ᵥ fun j => x (i, j)) := by
    rw [← blocks i]
    rfl
  rw [eq, map_smul]
  exact congrArg (fun P : MvPolynomial (Fin h) (ZMod n) =>
    (a.ratio b).val ^ s.D • P) (law _)

end TorusActions
end SectionConjecture.LogBound
