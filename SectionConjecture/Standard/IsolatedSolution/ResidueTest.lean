import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Transferring the isolation test along an algebraic residue extension

An open condition at the special solution is recorded by one polynomial
which does not vanish there. The residue field of a smaller valuation ring
may be too small for the geometric calculation. An embedding of an algebraic
extension into the test field lets us use the calculation there unchanged.
-/

namespace SectionConjecture.Standard.IsolatedSolution

open IsLocalRing MvPolynomial

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] {ι κ : Type*}

/-- It suffices to test integrality on the indicated principal open in
the geometric special fibre after an algebraic residue field extension. -/
theorem integral_of_residue_test (l : Type*) [Field l] [Algebra (ResidueField R) l]
    [Algebra.IsAlgebraic (ResidueField R) l] (c : ι → R) (F : κ → MvPolynomial ι R)
    (g : MvPolynomial ι R) (hg : eval c g ∉ maximalIdeal R)
    (h : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra l E] (y : ι → E),
      let φ := (algebraMap l E).comp ((algebraMap (ResidueField R) l).comp (residue R))
      (∀ j, eval₂ φ y (F j) = 0) → eval₂ φ y g ≠ 0 → ∀ i, IsIntegral l (y i))
    (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E]
    (hker : RingHom.ker (algebraMap R E) = maximalIdeal R)
    (y : ι → E) (hy : ∀ j, aeval y (F j) = 0)
    (hn : ∀ a : MvPolynomial ι R, eval c a ∉ maximalIdeal R → aeval y a ≠ 0) :
    ∀ i, IsIntegral R (y i) := by
  let f : ResidueField R →+* E := Ideal.Quotient.lift (maximalIdeal R) (algebraMap R E)
    fun x hx ↦ RingHom.mem_ker.mp (hker.symm ▸ hx)
  let := f.toAlgebra
  have : IsScalarTower R (ResidueField R) E := .of_algebraMap_eq fun _ ↦ rfl
  let j : l →ₐ[ResidueField R] E := IsAlgClosed.lift
  let := j.toRingHom.toAlgebra
  have : IsScalarTower (ResidueField R) l E :=
    .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have he : (algebraMap l E).comp ((algebraMap (ResidueField R) l).comp (residue R)) =
      algebraMap R E := by
    ext x
    rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
    rfl
  have h' := h E y
  dsimp only at h'
  rw [he] at h'
  intro i
  exact isIntegral_trans (A := ResidueField R) _ (isIntegral_trans (A := l) _ (h' hy (hn g hg) i))

end SectionConjecture.Standard.IsolatedSolution
