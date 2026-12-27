import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import SectionConjecture.Standard.BrauerLattice
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Specialization of split algebras over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`. If the generic
fibre of an algebra over `O` is a matrix algebra and the closed fibre is simple, then the closed
fibre is a matrix algebra (`exists_matrix_residueField`). It follows that a constant Brauer class on
a curve that vanishes at a closed point is split by the residue field
(`isSplittingField_residueField`).
-/

open IsLocalRing TauCeti TauCeti.BrauerGroup
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **Specialization of a splitting.** Let `O` be a discrete valuation ring with fraction field `K`
and residue field `κ`, and `T` a finite free `O`-algebra whose generic fibre is `M_N(K)`. If the
closed fibre of `T` is a simple ring, it is `M_N(κ)`: `T` stabilizes a lattice of `K^N`, and acts
on its reduction. -/
theorem exists_matrix_residueField {O K : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] {T : Type*} [Ring T]
    [Algebra O T] [Module.Finite O T] [Module.Free O T] [IsSimpleRing (ResidueField O ⊗[O] T)]
    {N : ℕ} (e : K ⊗[O] T ≃ₐ[K] Matrix (Fin N) (Fin N) K) :
    Nonempty (ResidueField O ⊗[O] T ≃ₐ[ResidueField O]
      Matrix (Fin N) (Fin N) (ResidueField O)) := by
  classical
  have hrank : Module.finrank O T = N * N := by
    have h := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange] at h
    simpa only [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] using h
  have hrank' : Module.finrank (ResidueField O) (ResidueField O ⊗[O] T) = N * N := by
    rw [Module.finrank_baseChange, hrank]
  have : NeZero N := ⟨by
    rintro rfl
    have : 0 < Module.finrank (ResidueField O) (ResidueField O ⊗[O] T) := Module.finrank_pos
    omega⟩
  let ρ : T →ₐ[O] Matrix (Fin N) (Fin N) K :=
    (e.toAlgHom.restrictScalars O).comp Algebra.TensorProduct.includeRight
  let L : Submodule O (Matrix (Fin N) (Fin N) K) := LinearMap.range ρ.toLinearMap
  have hL : L.FG :=
    Module.Finite.iff_fg.mp (inferInstance : Module.Finite O (LinearMap.range ρ.toLinearMap))
  obtain ⟨U, r, hr⟩ := BrauerLattice.exists_conj_integral (ρ : T →+* Matrix (Fin N) (Fin N) K) L hL
    fun t ↦ ⟨t, rfl⟩
  have hr' (a : O) : r (algebraMap O T a) = algebraMap O (Matrix (Fin N) (Fin N) O) a := by
    apply Matrix.map_injective (IsFractionRing.injective O K)
    apply (Units.isUnit U).mul_left_cancel
    dsimp only
    rw [← hr]
    change ρ (algebraMap O T a) * _ = _
    rw [ρ.commutes, Algebra.commutes, IsScalarTower.algebraMap_apply O K (Matrix _ _ K)]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.algebraMap_matrix_apply]
  let r₁ : T →ₐ[O] Matrix (Fin N) (Fin N) O := { r with commutes' := hr' }
  let r₂ : T →ₐ[O] Matrix (Fin N) (Fin N) (ResidueField O) :=
    (Algebra.ofId O (ResidueField O)).mapMatrix.comp r₁
  let f : ResidueField O ⊗[O] T →ₐ[ResidueField O] Matrix (Fin N) (Fin N) (ResidueField O) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) r₂ fun a t ↦ Algebra.commutes a _
  have hinj : Function.Injective f := RingHom.injective f.toRingHom
  have hbij : Function.Bijective f := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) (by
      rw [hrank', Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin])).mp hinj⟩
  exact ⟨AlgEquiv.ofBijective f hbij⟩

/-- Let `B` and `D` be finite free algebras over a discrete valuation ring `O`, with generic fibres
`A`, `A'` and closed fibres `M_n(κ)`, `C'` central simple. If the classes of `A` and `A'` are
inverse to each other, then the class of `C'` is trivial. -/
theorem mk_eq_one_of_mul_eq_one {O K : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    {B D : Type} [Ring B] [Algebra O B] [Module.Finite O B] [Module.Free O B]
    [Ring D] [Algebra O D] [Module.Finite O D] [Module.Free O D]
    (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
    [IsSimpleRing A] (A' : Type) [Ring A'] [Algebra K A'] [FiniteDimensional K A']
    [Algebra.IsCentral K A'] [IsSimpleRing A'] (e : K ⊗[O] B ≃ₐ[K] A) (d : K ⊗[O] D ≃ₐ[K] A')
    (C' : Type) [Ring C'] [Algebra (ResidueField O) C'] [FiniteDimensional (ResidueField O) C']
    [Algebra.IsCentral (ResidueField O) C'] [IsSimpleRing C'] {n : ℕ} [NeZero n]
    (e' : ResidueField O ⊗[O] B ≃ₐ[ResidueField O] Matrix (Fin n) (Fin n) (ResidueField O))
    (d' : ResidueField O ⊗[O] D ≃ₐ[ResidueField O] C')
    (h : mk (CSA.of K A) * mk (CSA.of K A') = 1) : mk (CSA.of (ResidueField O) C') = 1 := by
  let e₁ : K ⊗[O] (B ⊗[O] D) ≃ₐ[K] A ⊗[K] A' :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv O K B D).trans
      (Algebra.TensorProduct.congr e d)
  let e₂ : ResidueField O ⊗[O] (B ⊗[O] D) ≃ₐ[ResidueField O]
      Matrix (Fin n) (Fin n) (ResidueField O) ⊗[ResidueField O] C' :=
    (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv O (ResidueField O) B D).trans
      (Algebra.TensorProduct.congr e' d')
  have : IsSimpleRing (ResidueField O ⊗[O] (B ⊗[O] D)) :=
    IsSimpleRing.of_ringEquiv e₂.symm.toRingEquiv inferInstance
  obtain ⟨N, ⟨f⟩⟩ := (TauCeti.Algebra.isSplittingField_self_iff K (A ⊗[K] A')).mp
    ((mk_eq_one_iff_isSplittingField K _).mp
      ((mk_tensorProduct (CSA.of K A) (CSA.of K A')).trans h))
  obtain ⟨f'⟩ := exists_matrix_residueField (O := O) (e₁.trans f)
  have h3 : mk (CSA.of (ResidueField O) (Matrix (Fin n) (Fin n) (ResidueField O) ⊗[ResidueField O]
      C')) = 1 :=
    (mk_eq_one_iff_isSplittingField (ResidueField O) _).mpr
      ((TauCeti.Algebra.isSplittingField_self_iff (ResidueField O) _).mpr ⟨N, ⟨e₂.symm.trans f'⟩⟩)
  have h4 : mk (CSA.of (ResidueField O) (Matrix (Fin n) (Fin n) (ResidueField O))) = 1 :=
    (mk_eq_one_iff_isSplittingField (ResidueField O) _).mpr
      ((TauCeti.Algebra.isSplittingField_self_iff (ResidueField O) _).mpr ⟨n, ⟨AlgEquiv.refl⟩⟩)
  have h7 := (mk_tensorProduct (CSA.of (ResidueField O) (Matrix (Fin n) (Fin n) (ResidueField O)))
    (CSA.of (ResidueField O) C')).symm.trans h3
  rwa [h4, one_mul] at h7

/-- The class of the base change of the opposite algebra is the inverse. -/
theorem mk_baseChange_op (k K C : Type) [Field k] [Field K] [Algebra k K] [Ring C] [Algebra k C]
    [FiniteDimensional k C] [Algebra.IsCentral k C] [IsSimpleRing C] :
    mk (CSA.of K (K ⊗[k] Cᵐᵒᵖ)) = (mk (CSA.of K (K ⊗[k] C)))⁻¹ :=
  mk_eq_mk_of_algEquiv (A := CSA.of K (K ⊗[k] Cᵐᵒᵖ)) (B := CSA.op (CSA.of K (K ⊗[k] C)))
    (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv k K C)

/-- **A constant class takes its value at a point.** Let `O` be a discrete valuation ring with
fraction field `K` and residue field `κ`, containing a field `k`, and let `B` be an Azumaya algebra
over `O` with generic fibre `A` whose closed fibre is a matrix algebra over `κ`. If the class of
`A` in `Br(K)` is the image of the class of a central simple `k`-algebra `C`, then `κ` splits `C`.

This follows from the injectivity of `Br(O) → Br(K)` (M. Auslander and O. Goldman, *The Brauer group
of a commutative ring*, Trans. Amer. Math. Soc. 97 (1960), 367–409); here we apply
`mk_eq_one_of_mul_eq_one` to `B` and `O ⊗ Cᵒᵖ`. -/
theorem isSplittingField_residueField {k K O : Type} [Field k] [Field K] [Algebra k K]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O K] [IsFractionRing O K]
    [Algebra k O] [IsScalarTower k O K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] {B : Type} [Ring B]
    [Algebra O B] [IsAzumaya O B] (e : K ⊗[O] B ≃ₐ[K] A) {n : ℕ}
    (e' : ResidueField O ⊗[O] B ≃ₐ[ResidueField O] Matrix (Fin n) (Fin n) (ResidueField O))
    (C : Type) [Ring C] [Algebra k C] [FiniteDimensional k C] [Algebra.IsCentral k C]
    [IsSimpleRing C] (h : mk (CSA.of K (K ⊗[k] C)) = mk (CSA.of K A)) :
    TauCeti.Algebra.IsSplittingField k C (ResidueField O) := by
  have : Module.Free O B := Module.free_of_flat_of_isLocalRing
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := e'.toLinearEquiv.finrank_eq
    have h2 := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_baseChange] at h1 h2
    have h3 : 0 < Module.finrank K A := Module.finrank_pos
    rw [← h2, h1, Module.finrank_zero_of_subsingleton] at h3
    exact h3.false
  have : NeZero n := ⟨hn⟩
  have h1 := mk_eq_one_of_mul_eq_one (D := O ⊗[k] Cᵐᵒᵖ) A (K ⊗[k] Cᵐᵒᵖ) e
    (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k O Cᵐᵒᵖ K)
    (ResidueField O ⊗[k] Cᵐᵒᵖ) e'
    (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k O Cᵐᵒᵖ (ResidueField O))
    (by rw [mk_baseChange_op, h, mul_inv_cancel])
  rw [mk_baseChange_op, inv_eq_one] at h1
  exact (TauCeti.Algebra.isSplittingField_self_iff (ResidueField O) _).mp
    ((mk_eq_one_iff_isSplittingField (ResidueField O) _).mp h1)

end SectionConjecture.Standard
