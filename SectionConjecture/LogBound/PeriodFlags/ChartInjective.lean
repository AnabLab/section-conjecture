import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Algebra.Rat

/-!
# Injectivity from the chosen chart coordinates

The regular algebra need not be finite over the coordinate ring.
Its embedding into an algebraic extension of the coordinate field
already implies that a kernel meeting the coordinate ring trivially
is zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags.ChartField

open MvPolynomial

variable {ι A K B : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field K] [Algebra ℚ K] [CommRing B] [Algebra ℚ B]

omit [IsDomain A] in
/-- The coordinate ring need not be integrally closed. -/
theorem coordinate_algebraic (f : A →+* K) (hf : Function.Injective f)
    (x : ι → A) (basis : IsTranscendenceBasis ℚ (fun j => f (x j))) :
    letI := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] A).toRingHom.toAlgebra
    Algebra.IsAlgebraic (MvPolynomial ι ℚ) A := by
  let ff : A →ₐ[ℚ] K := ⟨f, f.map_rat_algebraMap⟩
  let m : MvPolynomial ι ℚ →+* A := (aeval x).toRingHom
  let := m.toAlgebra
  change Algebra.IsAlgebraic (MvPolynomial ι ℚ) A
  obtain ⟨indep, algebraic⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mp basis
  constructor
  intro a
  obtain ⟨p, hp, root⟩ := algebraic.1 (f a)
  refine ⟨p.map indep.repr.toRingHom, (Polynomial.map_ne_zero_iff indep.aevalEquiv.symm.injective).mpr hp, ?_⟩
  apply hf
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have eq : (f.comp m).comp indep.repr.toRingHom =
      algebraMap (Algebra.adjoin ℚ (Set.range fun i => f (x i))) K := by
    ext z
    change ff (aeval x (indep.repr z)) = z.val
    rw [comp_aeval_apply]
    exact indep.aeval_repr z
  change p.eval₂ ((f.comp m).comp indep.repr.toRingHom) (f a) = 0
  rw [eq]
  exact root

/-- Testing only the chosen coordinates suffices for injectivity. -/
theorem expansion_injective (f : A →+* K) (hf : Function.Injective f)
    (x : ι → A) (basis : IsTranscendenceBasis ℚ (fun j => f (x j)))
    (ρ : A →+* B) (ind : AlgebraicIndependent ℚ (fun j => ρ (x j))) :
    Function.Injective ρ := by
  let rr : A →ₐ[ℚ] B := ⟨ρ, ρ.map_rat_algebraMap⟩
  let m : MvPolynomial ι ℚ →+* A := (aeval x).toRingHom
  let := m.toAlgebra
  let := ρ.toAlgebra
  let := (ρ.comp m).toAlgebra
  have tower : IsScalarTower (MvPolynomial ι ℚ) A B := IsScalarTower.of_algebraMap_eq' rfl
  have alg : Algebra.IsAlgebraic (MvPolynomial ι ℚ) A := coordinate_algebraic f hf x basis
  have base : Function.Injective (algebraMap (MvPolynomial ι ℚ) B) := by
    intro p q eq
    change rr (aeval x p) = rr (aeval x q) at eq
    rw [comp_aeval_apply, comp_aeval_apply] at eq
    exact ind eq
  exact Algebra.IsAlgebraic.injective_tower_top A base

end SectionConjecture.LogBound.PeriodFlags.ChartField
