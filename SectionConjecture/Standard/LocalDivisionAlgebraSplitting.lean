import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.NumberTheory.Padics.LocalField
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.CentralSimple.BaseChange
import TauCeti.Algebra.CentralSimple.Index
import TauCeti.Algebra.CrossedProduct.Cohomology
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.CrossedProduct.Splitting.Class
-- Imported directly so that CI fetches their sources: files of TauCeti that the compatibility
-- patch changes import them, and CI does not follow the imports of those files.
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import SectionConjecture.Ported.TauCeti.Brauer.Splitting
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap

/-!
# Splitting of central division algebras over p-adic fields

Let `k` be a finite extension of `ℚ_p` and `D` a central division `k`-algebra of degree `d`.
A finite extension `L/k` of degree divisible by `d` splits `D`: restriction `Br(k) → Br(L)`
multiplies invariants by `[L : k]`, and the invariant of `D` has order `d`. So `D ⊗_k L` is a
matrix algebra over `L`, and it has zero divisors as soon as `d > 1`.
-/

open scoped TensorProduct

namespace SectionConjecture.Standard

open TauCeti

section SplittingCocycle

variable {k E : Type} [Field k] [Field E] [Algebra k E] {D : Type} [Ring D] [Algebra k D]
  {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (φ : E ⊗[k] D ≃ₐ[E] Matrix n n E)
  (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]

/-- A splitting `E ⊗[k] D ≃ Mₙ(E)` read as a splitting of the base change `F ⊗[k] D`, for an
intermediate field `k ⊆ F ⊆ E`. -/
noncomputable def splittingOfTower : E ⊗[F] (F ⊗[k] D) ≃ₐ[E] Matrix n n E :=
  (TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k F D E).trans φ

omit [Nonempty n] in
/-- The automorphisms of `Mₙ(E)` attached to `splittingOfTower φ F` are those of `φ` at the
underlying `k`-automorphisms. -/
theorem splittingAut_splittingOfTower (σ : E ≃ₐ[F] E) (m : Matrix n n E) :
    splittingAut (splittingOfTower φ F) σ m = splittingAut φ (σ.restrictScalars k) m := by
  have key (t : E ⊗[k] D) : TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k F D E
      (Algebra.TensorProduct.congr σ AlgEquiv.refl
        ((TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv k F D E).symm t)) =
      Algebra.TensorProduct.congr (σ.restrictScalars k) AlgEquiv.refl t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e d => simp
  rw [splittingAut_apply, splittingAut_apply]
  simp only [splittingOfTower, AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply, key]
  rfl

/-- The chosen conjugators of `φ`, at the underlying `k`-automorphisms, are conjugators for
`splittingOfTower φ F`. -/
theorem splittingConjugator_restrictScalars_conj (σ : E ≃ₐ[F] E) (m : Matrix n n E) :
    (splittingConjugator φ (σ.restrictScalars k) : Matrix n n E) * m *
        ((splittingConjugator φ (σ.restrictScalars k))⁻¹ : Matrix.GeneralLinearGroup n E) =
      splittingAut (splittingOfTower φ F) σ m := by
  rw [splittingAut_splittingOfTower, Matrix.coe_units_inv, splittingConjugator_mul_mul_inv]

/-- The cocycle of `splittingOfTower φ F` for the conjugators of `φ`. -/
noncomputable def towerCocycle : TwoCocycle F E :=
  TwoCocycle.ofConjugators (splittingOfTower φ F)
    (fun σ ↦ splittingConjugator φ (σ.restrictScalars k))
    (splittingConjugator_restrictScalars_conj φ F)

/-- `towerCocycle φ F` is the cocycle of `φ` at the underlying `k`-automorphisms. -/
theorem towerCocycle_toFun (σ τ : E ≃ₐ[F] E) :
    (towerCocycle φ F).toFun σ τ =
      (cocycleOfSplitting φ).toFun (σ.restrictScalars k) (τ.restrictScalars k) := by
  rw [towerCocycle, TwoCocycle.ofConjugators_toFun_eq_iff]
  have h := scalar_cocycleOfSplitting_mul φ (σ.restrictScalars k) (τ.restrictScalars k)
  have hm : (σ * τ).restrictScalars k = σ.restrictScalars k * τ.restrictScalars k :=
    map_mul (AlgEquiv.restrictScalarsHom k) σ τ
  rw [hm]
  exact h

/-- The cocycle of `splittingOfTower φ F` is cohomologous to `towerCocycle φ F`. -/
theorem cohomologous_towerCocycle :
    (cocycleOfSplitting (splittingOfTower φ F)).Cohomologous (towerCocycle φ F) :=
  TwoCocycle.cohomologous_ofConjugators _ _ _ _ _

variable [Normal k E]

/-- The class of `towerCocycle φ F` is the restriction of the class of `cocycleOfSplitting φ` to
`Gal(E/F)`. -/
theorem cohomologyClass_towerCocycle :
    (towerCocycle φ F).cohomologyClass =
      groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k))
        (unitsBaseChangeHom k E F E) 2 (cocycleOfSplitting φ).cohomologyClass := by
  rw [TwoCocycle.cohomologyClass_def, TwoCocycle.cohomologyClass_def,
    groupCohomology.H2π_comp_map_apply]
  congr 1
  refine Subtype.ext (funext fun p ↦ ?_)
  obtain ⟨σ, τ⟩ := p
  have h (g : Gal(E/F)) :
      AlgEquiv.restrictNormalHom E (g.restrictScalars k) = g.restrictScalars k := by
    rw [AlgEquiv.restrictNormalHom_id]; rfl
  change Additive.ofMul ((towerCocycle φ F).toFun σ τ) = Additive.ofMul (Units.map
    (algebraMap E E : E →* E) ((cocycleOfSplitting φ).toFun
      (AlgEquiv.restrictNormalHom E (σ.restrictScalars k))
      (AlgEquiv.restrictNormalHom E (τ.restrictScalars k))))
  rw [h, h, towerCocycle_toFun]
  congr 1

end SplittingCocycle

section Criterion

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  {B : Type} [Ring B] [Algebra F B] [Algebra.IsCentral F B] [IsSimpleRing B]
  [FiniteDimensional F B] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
  (ψ : E ⊗[F] B ≃ₐ[E] Matrix n n E)

/-- A central simple algebra `B` over `F`, split by a finite Galois `E/F` through `ψ`, is split by
`F` itself exactly when the cocycle of `ψ` has trivial class in `H²(Gal(E/F), Eˣ)`. -/
theorem isSplittingField_self_iff_cohomologyClass_eq_zero :
    Algebra.IsSplittingField F B F ↔ (cocycleOfSplitting ψ).cohomologyClass = 0 := by
  rw [← BrauerGroup.mk_eq_one_iff_isSplittingField,
    ← BrauerGroup.crossedProductClass_cocycleOfSplitting ψ,
    BrauerGroup.crossedProductClass_eq_one_iff, TwoCocycle.cohomologous_iff_cohomologyClass_eq]
  have h : (1 : TwoCocycle F E).cohomologyClass = 0 := by
    have h0 : (1 : TwoCocycle F E).toCocycles₂ = 0 :=
      Subtype.ext (funext fun p ↦ by simp; rfl)
    rw [TwoCocycle.cohomologyClass_def, h0, map_zero]
  rw [h, eq_comm]

end Criterion

section Invariant

open TauCeti.ClassFieldTheory

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] (E : Type) [Field E] [Algebra k E] [FiniteDimensional k E]
  [IsGalois k E] (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E]

/-- For a finite Galois extension `E/k` of nonarchimedean local fields and an intermediate field
`F`, a class of `H²(Gal(E/k), Eˣ)` restricts to zero in `H²(Gal(E/F), Eˣ)` exactly when `[F : k]`
kills the invariant of the Brauer class it inflates to. -/
theorem map_restrict_eq_zero_iff (σ : E →ₐ[k] SeparableClosure k)
    (y : groupCohomology (Rep.ofMulDistribMulAction Gal(E/k) Eˣ) 2) :
    groupCohomology.map ((AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom k))
        (unitsBaseChangeHom k E F E) 2 y = 0 ↔
      Module.finrank k F • invMap k (relBrInfl k E σ y) = 0 := by
  have : FiniteDimensional k F := FiniteDimensional.left k F E
  have : FiniteDimensional F E := FiniteDimensional.right k F E
  have : IsGalois F E := IsGalois.tower_top_of_isGalois k F E
  let _ := finiteExtensionValuativeRel k F
  let _ := finiteExtensionNormedFieldTopology k F
  have := finiteExtension_isNonarchimedeanLocalField k F
  have := finiteExtension_valuativeExtension k F
  let σ' : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let τ : F →ₐ[k] SeparableClosure k := σ.comp (IsScalarTower.toAlgHom k F E)
  rw [← (relBrInfl_injective F E σ').eq_iff, map_zero,
    ← brBaseChange_relBrInfl k F E E σ σ' y, brBaseChange_eq_brRes k F τ,
    ← (invMap F).injective.eq_iff, map_zero, invMap_brRes]

end Invariant

section Assembly

open TauCeti.ClassFieldTheory

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {E : Type} [Field E] [Algebra k E] [FiniteDimensional k E]
  [IsGalois k E] {D : Type} [Ring D] [Algebra k D] [Algebra.IsCentral k D] [IsSimpleRing D]
  [FiniteDimensional k D] {m : ℕ} [NeZero m] (φ : E ⊗[k] D ≃ₐ[E] Matrix (Fin m) (Fin m) E)
  (σ : E →ₐ[k] SeparableClosure k)

/-- An intermediate field `F` of a finite Galois splitting field `E/k` of `D` splits `D` exactly
when `[F : k]` kills the invariant of `D`, read through the cocycle of a splitting over `E`. -/
theorem isSplittingField_iff_finrank_nsmul_eq_zero (F : Type) [Field F] [Algebra k F]
    [Algebra F E] [IsScalarTower k F E] :
    Algebra.IsSplittingField k D F ↔ Module.finrank k F •
      invMap k (relBrInfl k E σ (cocycleOfSplitting φ).cohomologyClass) = 0 := by
  have : FiniteDimensional F E := FiniteDimensional.right k F E
  have : IsGalois F E := IsGalois.tower_top_of_isGalois k F E
  have : FiniteDimensional k F := FiniteDimensional.left k F E
  rw [← Algebra.isSplittingField_baseChange_self_iff,
    isSplittingField_self_iff_cohomologyClass_eq_zero (splittingOfTower φ F),
    (TwoCocycle.cohomologyClass_eq_iff _ _).2 (cohomologous_towerCocycle φ F),
    cohomologyClass_towerCocycle, map_restrict_eq_zero_iff]

end Assembly

/-- A ring isomorphic to `Mₘ(L)` with `m ≥ 2` is not a domain. -/
theorem not_isDomain_of_ringEquiv_matrix {R L : Type*} [Ring R] [Field L] {m : ℕ} (hm : 1 < m)
    (e : R ≃+* Matrix (Fin m) (Fin m) L) : ¬ IsDomain R := by
  intro _
  let a : Matrix (Fin m) (Fin m) L := Matrix.single ⟨0, by omega⟩ ⟨1, hm⟩ 1
  have ha : a ≠ 0 := fun h ↦ by
    simpa [a] using congrFun (congrFun h ⟨0, by omega⟩) ⟨1, hm⟩
  have h2 : e.symm a * e.symm a = 0 := by
    rw [← map_mul]
    simp [a, Matrix.single_mul_single_of_ne, Fin.ext_iff]
  exact ha (by simpa using mul_self_eq_zero.1 h2)

section Splitting

variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

/-- **The splitting theorem over a local field of characteristic zero**, for fields in `Type`:
a finite extension `L/k` of degree divisible by `d` splits a central simple `k`-algebra of index
`d` and dimension `d²`. -/
theorem isSplittingField_of_dvd_finrank [CharZero k] (D : Type) [Ring D] [Algebra k D]
    [Algebra.IsCentral k D] [IsSimpleRing D] [FiniteDimensional k D] (d : ℕ)
    (hidx : Algebra.index k D = d) (hD : Module.finrank k D = d ^ 2) (L : Type) [Field L]
    [Algebra k L] [FiniteDimensional k L] (hL : d ∣ Module.finrank k L) :
    Algebra.IsSplittingField k D L := by
  -- A maximal subfield `M` of `D`, of degree `d`, splits `D`.
  obtain ⟨M, _, _, _, hMd, hM⟩ := Algebra.exists_isSplittingField_finrank_eq_index k D
  rw [hidx] at hMd
  -- A finite Galois extension `E/k` containing `M` and `L`.
  let fM : M →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let fL : L →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  have : FiniteDimensional k fM.fieldRange :=
    (AlgEquiv.ofInjectiveField fM).toLinearEquiv.finiteDimensional
  have : FiniteDimensional k fL.fieldRange :=
    (AlgEquiv.ofInjectiveField fL).toLinearEquiv.finiteDimensional
  let E : IntermediateField k (AlgebraicClosure k) :=
    IntermediateField.normalClosure k ↥(fM.fieldRange ⊔ fL.fieldRange) (AlgebraicClosure k)
  have : IsGalois k E := {}
  have hME : fM.fieldRange ≤ E := le_sup_left.trans (IntermediateField.le_normalClosure _)
  have hLE : fL.fieldRange ≤ E := le_sup_right.trans (IntermediateField.le_normalClosure _)
  let iM : M →ₐ[k] E :=
    (IntermediateField.inclusion hME).comp (AlgEquiv.ofInjectiveField fM).toAlgHom
  let iL : L →ₐ[k] E :=
    (IntermediateField.inclusion hLE).comp (AlgEquiv.ofInjectiveField fL).toAlgHom
  let _ : Algebra M E := iM.toRingHom.toAlgebra
  let _ : Algebra L E := iL.toRingHom.toAlgebra
  have : IsScalarTower k M E := .of_algebraMap_eq fun c ↦ (iM.commutes c).symm
  have : IsScalarTower k L E := .of_algebraMap_eq fun c ↦ (iL.commutes c).symm
  -- A splitting of `D` over `E` and its cocycle.
  obtain ⟨m, ⟨φ⟩⟩ := (Algebra.isSplittingField_iff k D E).1
    (Algebra.IsSplittingField.of_isScalarTower k D M hM E)
  have hm : m ^ 2 = d ^ 2 := (Algebra.finrank_eq_sq_of_algEquiv_matrix k D E φ).symm.trans hD
  have : NeZero m := ⟨fun h ↦ by
    have := Module.finrank_pos (R := k) (M := D)
    rw [hD, ← hm, h] at this
    simp at this⟩
  let σ : E →ₐ[k] SeparableClosure k := IsSepClosed.lift
  have hMx := (isSplittingField_iff_finrank_nsmul_eq_zero k φ σ M).1 hM
  obtain ⟨t, ht⟩ := hL
  rw [hMd] at hMx
  rw [isSplittingField_iff_finrank_nsmul_eq_zero k φ σ L, ht, mul_nsmul, hMx,
    nsmul_zero]

end Splitting

section Transport

/-- The goal for fields and algebras in `Type`, for a central simple algebra of index `d`. -/
theorem not_isDomain_tensor_of_dvd_finrank_of_type (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (D : Type) [Ring D] [Algebra k D]
    [Algebra.IsCentral k D] [IsSimpleRing D] [FiniteDimensional k D] (d : ℕ) (hd : 1 < d)
    (hidx : Algebra.index k D = d) (hD : Module.finrank k D = d ^ 2) (L : Type) [Field L]
    [Algebra k L] [FiniteDimensional k L] (hL : d ∣ Module.finrank k L) :
    ¬ IsDomain (D ⊗[k] L) := by
  let _ := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let _ := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨m, ⟨e⟩⟩ := (Algebra.isSplittingField_iff k D L).1
    (isSplittingField_of_dvd_finrank k D d hidx hD L hL)
  have hm : m ^ 2 = d ^ 2 := (Algebra.finrank_eq_sq_of_algEquiv_matrix k D L e).symm.trans hD
  rw [Nat.pow_left_injective two_ne_zero hm] at e
  exact not_isDomain_of_ringEquiv_matrix hd
    ((Algebra.TensorProduct.comm k D L).toRingEquiv.trans e.toRingEquiv)

/-- Tensor products over isomorphic base fields agree: if `k → k₀` is surjective and `D`, `L`
are `k₀`-algebras compatibly, then `D ⊗[k₀] L ≃ D ⊗[k] L`. -/
noncomputable def tensorRingEquivOfSurjective {k k₀ D L : Type*} [Field k] [Field k₀] [Ring D]
    [Ring L] [Algebra k k₀] [Algebra k D] [Algebra k₀ D] [Algebra k L] [Algebra k₀ L]
    [IsScalarTower k k₀ D] [IsScalarTower k k₀ L] (hk : Function.Surjective (algebraMap k k₀)) :
    D ⊗[k₀] L ≃+* D ⊗[k] L :=
  have : TensorProduct.CompatibleSMul k k₀ D L := ⟨fun r m n ↦ by
    obtain ⟨c, rfl⟩ := hk r
    rw [algebraMap_smul, algebraMap_smul, TensorProduct.smul_tmul]⟩
  have : TensorProduct.CompatibleSMul k₀ k D L := ⟨fun r m n ↦ by
    rw [← algebraMap_smul k₀ r m, ← algebraMap_smul k₀ r n, TensorProduct.smul_tmul]⟩
  let f := TensorProduct.equivOfCompatibleSMul k k₀ k D L
  { toFun := f
    invFun := f.symm
    left_inv := f.left_inv
    right_inv := f.right_inv
    map_add' := f.map_add
    map_mul' := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
      | tmul a b =>
        induction y using TensorProduct.inductionOn with
        | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
        | tmul c e =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          change (a * c) ⊗ₜ[k] (b * e) = (a ⊗ₜ[k] b) * (c ⊗ₜ[k] e)
          rw [Algebra.TensorProduct.tmul_mul_tmul] }

/-- Transport of the goal along an isomorphism `k ≃ k₀` with `k₀` in `Type`. -/
theorem not_isDomain_tensor_of_algebraMap_bijective (p : ℕ) [Fact p.Prime] {k : Type*}
    {k₀ : Type} {D : Type*} {L : Type*} [Field k] [Field k₀] [DivisionRing D] [Field L]
    [Algebra k k₀] [Algebra k D] [Algebra k₀ D] [Algebra k L] [Algebra k₀ L]
    [IsScalarTower k k₀ D] [IsScalarTower k k₀ L] [Algebra ℚ_[p] k₀] [FiniteDimensional ℚ_[p] k₀]
    [Algebra.IsCentral k D] [FiniteDimensional k D] [FiniteDimensional k L]
    (hk : Function.Bijective (algebraMap k k₀)) (d : ℕ) (hd : 1 < d)
    (hD : Module.finrank k D = d ^ 2) (hL : d ∣ Module.finrank k L) :
    ¬ IsDomain (D ⊗[k] L) := by
  have hk1 : Module.finrank k k₀ = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId k k₀) hk).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  have : FiniteDimensional k₀ D := Module.Finite.of_restrictScalars_finite k k₀ D
  have : FiniteDimensional k₀ L := Module.Finite.of_restrictScalars_finite k k₀ L
  have hD₀ : Module.finrank k₀ D = d ^ 2 := by
    rw [← hD, ← Module.finrank_mul_finrank k k₀ D, hk1, one_mul]
  have hL₀ : d ∣ Module.finrank k₀ L := by
    rwa [← one_mul (Module.finrank k₀ L), ← hk1, Module.finrank_mul_finrank k k₀ L]
  have : Algebra.IsCentral k₀ D := ⟨fun z hz ↦ by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out (K := k) (D := D)
      (Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz)))
    exact Algebra.mem_bot.2 ⟨algebraMap k k₀ c, (IsScalarTower.algebraMap_apply k k₀ D c).symm⟩⟩
  -- Copies `L₀` of `L` and `D₀` of `D` in `Type`.
  let ιL : L →ₐ[k₀] AlgebraicClosure k₀ := IsAlgClosed.lift
  let eL : L ≃ₐ[k₀] ιL.fieldRange := AlgEquiv.ofInjectiveField ιL
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank k₀ D = n := ⟨_, rfl⟩
  let b := Module.finBasisOfFinrankEq k₀ D hn
  let φD : D →ₐ[k₀] Matrix (Fin n) (Fin n) k₀ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lmul k₀ D)
  have hφD : Function.Injective φD := (LinearMap.toMatrixAlgEquiv b).injective.comp
    fun x y h ↦ by simpa using congrArg (fun f : Module.End k₀ D ↦ f 1) h
  let eD : D ≃ₐ[k₀] φD.range := AlgEquiv.ofInjective φD hφD
  have : Algebra.IsCentral k₀ φD.range := ⟨fun z hz ↦ by
    have hz' : eD.symm z ∈ Subalgebra.center k₀ D := Subalgebra.mem_center_iff.2 fun w ↦ by
      apply eD.injective
      simp only [map_mul, AlgEquiv.apply_symm_apply]
      exact Subalgebra.mem_center_iff.1 hz (eD w)
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hz')
    exact Algebra.mem_bot.2 ⟨c, by rw [← eD.commutes, hc, AlgEquiv.apply_symm_apply]⟩⟩
  have : IsSimpleRing φD.range := IsSimpleRing.of_ringEquiv eD.toRingEquiv inferInstance
  have : FiniteDimensional k₀ φD.range := eD.toLinearEquiv.finiteDimensional
  have : FiniteDimensional k₀ ιL.fieldRange := eL.toLinearEquiv.finiteDimensional
  have hidx : Algebra.index k₀ φD.range = d := by
    rw [← Algebra.index_eq_of_algEquiv eD, Algebra.index_eq_deg_of_divisionRing,
      Algebra.deg_eq_of_finrank_eq_sq hD₀]
  have h := not_isDomain_tensor_of_dvd_finrank_of_type p k₀ φD.range d hd hidx
    (eD.toLinearEquiv.finrank_eq.symm.trans hD₀) ιL.fieldRange (eL.toLinearEquiv.finrank_eq ▸ hL₀)
  let e : φD.range ⊗[k₀] ιL.fieldRange ≃+* D ⊗[k] L :=
    (Algebra.TensorProduct.congr eD eL).symm.toRingEquiv.trans
      (tensorRingEquivOfSurjective hk.2)
  intro _
  exact h (Function.Injective.isDomain e.toRingHom e.injective)

end Transport

/-- **Standard result.** Let `k` be a finite extension of `ℚ_p`, `D` a central division
`k`-algebra of dimension `d²` with `d > 1`, and `L/k` a finite field extension whose degree is
divisible by `d`. Then `D ⊗_k L` is not a domain.

For a finite extension `L/k` of degree `n`, restriction `Br(k) → Br(L)` multiplies invariants
by `n`: `inv_L (Res x) = n · inv_k x` (J.-P. Serre, *Local Fields*, GTM 67, Chapter XIII, §3,
Proposition 7; so `L` splits every class whose order divides `n`, ibid., corollaries to
Proposition 7). Over a local field the order of the class of `D` equals its index `d`
(R. S. Pierce, *Associative Algebras*, GTM 88, §17.10). Hence `d ∣ n` gives
`D ⊗_k L ≅ M_d(L)`, which has nonzero nilpotent elements for `d > 1`.

Searched Mathlib, openai/math, TauCeti and the other pinned dependencies: Mathlib has central
simple algebras (`Algebra.IsCentral`), and TauCeti and this repository
(`SectionConjecture/Ported/TauCeti/Brauer/BaseChange.lean`,
`map_baseChange_eq_zero_of_finrank_dvd`) have the cohomological Brauer group of a local field
and its restriction to extensions of divisible degree, but nothing connects these cohomology
classes to the base change of central division algebras. -/
theorem not_isDomain_tensor_of_dvd_finrank (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (D : Type*) [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D] (d : ℕ) (hd : 1 < d)
    (hD : Module.finrank k D = d ^ 2) (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k L] (hL : d ∣ Module.finrank k L) :
    ¬ IsDomain (D ⊗[k] L) := by
  -- A copy `k₀` of `k` in `Type`, and `D`, `L` as `k₀`-algebras through it.
  have : Nontrivial ℚ_[p] := ⟨⟨0, 1, zero_ne_one⟩⟩
  have : Algebra.IsAlgebraic ℚ_[p] k := Algebra.IsAlgebraic.of_finite ℚ_[p] k
  let ι : k →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
  let ek : k ≃ₐ[ℚ_[p]] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional ℚ_[p] ι.fieldRange := ek.toLinearEquiv.finiteDimensional
  let _ : Algebra ι.fieldRange D := Algebra.compHom D (ek.symm : ι.fieldRange →+* k)
  let _ : Algebra ι.fieldRange L := Algebra.compHom L (ek.symm : ι.fieldRange →+* k)
  let _ : Algebra k ι.fieldRange := Algebra.compHom ι.fieldRange (ek : k →+* ι.fieldRange)
  have : IsScalarTower k ι.fieldRange D :=
    .of_algebraMap_eq fun c ↦ (congrArg (algebraMap k D) (ek.symm_apply_apply c)).symm
  have : IsScalarTower k ι.fieldRange L :=
    .of_algebraMap_eq fun c ↦ (congrArg (algebraMap k L) (ek.symm_apply_apply c)).symm
  exact not_isDomain_tensor_of_algebraMap_bijective p ek.bijective d hd hD hL

end SectionConjecture.Standard
