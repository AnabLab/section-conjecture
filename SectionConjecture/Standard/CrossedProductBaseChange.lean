import SectionConjecture.Standard.BrauerLocalCocycle
import SectionConjecture.Standard.LocalDivisionAlgebraSplitting
import SectionConjecture.Standard.Tsen
import TauCeti.Algebra.CentralSimple.SplittingDescent
import TauCeti.Algebra.CrossedProduct.Comap

/-!
# Splitting fields and crossed products in towers of fields

Splitting fields descend to finite Galois layers, and crossed products commute with extension
of the base field.

* A central simple `F`-algebra that is split by a Galois extension `L/F` is split by a finite Galois
  extension of `F` inside `L` (`exists_finiteGalois_isSplittingField`). Over the function field of a
  curve over an algebraically closed field every central simple algebra is split
  (`isSplittingField_self_of_curve`, Tsen's theorem).
* Let `k'/k` and `E/F` be finite Galois extensions with `k ⊆ F` and `k' ⊆ E`, such that restriction
  is an isomorphism `Gal(E/F) ≅ Gal(k'/k)`. The crossed product of a cocycle of `k'/k` becomes over
  `F` the crossed product of the same cocycle, regarded as a cocycle of `E/F`
  (`mk_tensor_crossedProduct`).

See P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006).
-/

open TauCeti TauCeti.BrauerGroup
open scoped TensorProduct

namespace SectionConjecture.Standard

variable {k F k' E : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Algebra k k'] [Field E]
  [Algebra F E] [FiniteDimensional k k'] [IsGalois k k'] [FiniteDimensional F E] [IsGalois F E]

/-- If restriction `θ : Gal(E/F) → Gal(k'/k)` is an
isomorphism, then `F ⊗ (k', c)` is Brauer equivalent to (indeed isomorphic to) the crossed product
`(E, c)`. The algebra comparison uses `TauCeti.CrossedProduct.lift` and equality of dimensions. -/
theorem mk_tensor_crossedProduct (θ : (E ≃ₐ[F] E) ≃* (k' ≃ₐ[k] k')) (ι : k' →+* E)
    (hι : ∀ x : k, ι (algebraMap k k' x) = algebraMap F E (algebraMap k F x))
    (hθ : ∀ g x, ι (θ g x) = g (ι x)) (c : TwoCocycle k k') (c' : TwoCocycle F E)
    (hc : ∀ g h, (c'.toFun g h : E) = ι (c.toFun (θ g) (θ h))) :
    mk (CSA.of F (F ⊗[k] CrossedProduct c)) = crossedProductClass c' := by
  let : Algebra k (CrossedProduct c') := Algebra.compHom _ (algebraMap k F)
  have : IsScalarTower k F (CrossedProduct c') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f : k' →ₐ[k] CrossedProduct c' :=
    { ((CrossedProduct.inc c' : E →+* CrossedProduct c').comp ι) with
      commutes' := fun x ↦ by
        change CrossedProduct.inc c' (ι (algebraMap k k' x)) = _
        rw [hι, AlgHom.commutes]
        rfl }
  have hf (x : k') : f x = CrossedProduct.inc c' (ι x) := rfl
  let g : CrossedProduct c →ₐ[k] CrossedProduct c' :=
    CrossedProduct.lift f (fun σ ↦ CrossedProduct.basis c' (θ.symm σ))
      (fun σ x ↦ by
        rw [hf, hf, CrossedProduct.basis_mul_inc, ← hθ, MulEquiv.apply_symm_apply])
      (fun σ τ ↦ by
        rw [CrossedProduct.basis_mul_basis, hf, hc, map_mul θ.symm,
          MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
      (by
        rw [map_one, CrossedProduct.basis_one, hf, hc, map_one])
  let G : F ⊗[k] CrossedProduct c →ₐ[F] CrossedProduct c' :=
    Algebra.TensorProduct.lift (Algebra.ofId F _) g fun a b ↦ Algebra.commutes a (g b)
  have hinj : Function.Injective G :=
    RingHom.injective G.toRingHom
  have hdim : Module.finrank F (F ⊗[k] CrossedProduct c) =
      Module.finrank F (CrossedProduct c') := by
    rw [Module.finrank_baseChange, CrossedProduct.finrank_eq_finrank_sq,
      CrossedProduct.finrank_eq_finrank_sq, ← IsGalois.card_aut_eq_finrank,
      ← IsGalois.card_aut_eq_finrank F E, Nat.card_congr θ.toEquiv]
  have hbij : Function.Bijective G :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := G.toLinearMap) hdim).mp hinj⟩
  exact mk_eq_mk_of_algEquiv (AlgEquiv.ofBijective G hbij)

section Splitting

/-- If a Galois extension `L/F` splits `A`,
then so does a finite Galois extension of `F` inside `L`. Apply finite splitting descent and take
the normal closure of the resulting intermediate field. -/
theorem exists_finiteGalois_isSplittingField {F A L : Type} [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A] [Field L] [Algebra F L]
    [IsGalois F L] (h : TauCeti.Algebra.IsSplittingField F A L) :
    ∃ E : FiniteGaloisIntermediateField F L, TauCeti.Algebra.IsSplittingField F A E := by
  obtain ⟨E, hfinite, hsplit⟩ :=
    TauCeti.Algebra.exists_intermediateField_isSplittingField_finiteDimensional h
  have := hfinite
  let M := IntermediateField.normalClosure F E L
  let i := IntermediateField.inclusion (IntermediateField.le_normalClosure E : E ≤ M)
  let : Algebra E M := i.toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algHom i
  exact ⟨{ toIntermediateField := M },
    TauCeti.Algebra.IsSplittingField.of_isScalarTower F A E hsplit M⟩

/-- **Tsen's theorem** for central simple algebras over the function field of a curve over an
algebraically closed field. -/
theorem isSplittingField_self_of_curve {κ F B : Type} [Field κ] [IsAlgClosed κ] [Field F]
    [CharZero F] [Algebra κ F] (hF : IsCurveFunctionField κ F) [Ring B] [Algebra F B]
    [FiniteDimensional F B] [Algebra.IsCentral F B] [IsSimpleRing B] :
    TauCeti.Algebra.IsSplittingField F B F := by
  have h1 := TauCeti.Algebra.isSplittingField_of_isSepClosed F B (AlgebraicClosure F)
  have : IsGalois F (AlgebraicClosure F) := {}
  obtain ⟨E, hE⟩ := exists_finiteGalois_isSplittingField h1
  obtain ⟨m, ⟨φ⟩⟩ := (TauCeti.Algebra.isSplittingField_iff F B E).mp hE
  have : NeZero m := ⟨ne_zero_of_algEquiv_matrix E φ⟩
  rw [isSplittingField_self_iff_cohomologyClass_eq_zero φ]
  have := subsingleton_groupCohomology_two_units_of_norm (E := F) (L := E)
    (fun _ B _ _ _ _ _ hA ↦ norm_surjective_of_curve (L := B) hA) hF
  exact Subsingleton.elim _ _

end Splitting

end SectionConjecture.Standard
