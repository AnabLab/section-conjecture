import SectionConjecture.Standard.GeneralLinearHilbert90
import SectionConjecture.Standard.GeometricMonodromy
import SectionConjecture.Standard.InvariantDivisorDegree
import SectionConjecture.Standard.ObstructionDeterminant
import SectionConjecture.Standard.SplittingUnitCocycle
import TauCeti.Algebra.CentralSimple.Splitting

/-!
# The function field of a curve splits the Brauer obstructions

Let `X` be a curve over a field `k` of characteristic zero with function field `F`, and `D` a
central simple `k`-algebra with descent data `A_σ ∈ GL_n(K̄)`, `A_σ · σ(A_τ) = c(σ, τ) A_{στ}`
(`exists_splitting_unitCocycle`). If `c` is the obstruction of an invariant divisor class on
`X_{K̄}`, that is, `g_σ · σ g_τ = c(σ, τ) g_{στ}` for functions `g_σ` on `X_{K̄}`, then `g_σ⁻¹ A_σ`
is a one-cocycle with values in `GL_n` of the function field of `X_{K̄}`. By Hilbert's Theorem 90 it
is a coboundary, and so `F ⊗ D` is a matrix algebra (`IsObstruction.isSplittingField`).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension Matrix
open scoped TensorProduct

/-- A function on `X_{K̄}` that is invariant under `Gal(K̄/k)` comes from `X`. -/
theorem exists_inc_eq_of_forall_extendConstants_eq {k F : Type} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsCurveFunctionField k F)
    [IsFractionRing (Kbar k F ⊗[k] F) (geomField k F)] {x : geomField k F}
    (hx : ∀ σ : Gal(Kbar k F/k), extendConstants (E := F) (L := geomField k F) σ x = x) :
    ∃ y : F, inc (K := k) (Kbar k F) (geomField k F) y = x := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsGalois F (Ω F) := IsAlgClosure.isGalois F (Ω F)
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x : Ω F)).mpr
    fun g : Gal(Ω F/F) ↦ by rw [← extendConstants_geomField hF g x, hx]
  refine ⟨y, Subtype.ext ?_⟩
  rw [← hy]
  change ((geomTensor k F (1 ⊗ₜ[k] y) : geomField k F) : Ω F) = _
  rw [coe_geomTensor_tmul, OneMemClass.coe_one, one_mul]

/-- A homomorphism from a central simple algebra `D` of dimension `n²` to `M_n(F)` splits `D`. -/
theorem isSplittingField_of_algHom {k F D : Type} [Field k] [Field F] [Algebra k F] [Ring D]
    [Algebra k D] [FiniteDimensional k D] [Algebra.IsCentral k D] [IsSimpleRing D] {n : ℕ}
    [NeZero n] (hD : Module.finrank k D = n ^ 2) (f : D →ₐ[k] Matrix (Fin n) (Fin n) F) :
    TauCeti.Algebra.IsSplittingField k D F := by
  let f' : F ⊗[k] D →ₐ[F] Matrix (Fin n) (Fin n) F := Algebra.TensorProduct.lift
    (Algebra.ofId F _) f fun a x ↦ Algebra.commutes a (f x)
  have hinj : Function.Injective f' :=
    RingHom.injective (f' : F ⊗[k] D →+* Matrix (Fin n) (Fin n) F)
  have hdim : Module.finrank F (F ⊗[k] D) = Module.finrank F (Matrix (Fin n) (Fin n) F) := by
    rw [Module.finrank_baseChange, hD, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      mul_one, sq]
  exact ⟨n, ⟨AlgEquiv.ofBijective f'
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f'.toLinearMap)).mp hinj⟩⟩⟩

/-- If descent matrices for a central simple algebra `D` have scalar cocycle `c` and `c` is a
Brauer obstruction on a curve `X`, its function field `F` splits `D`, provided invariant geometric
functions descend to `F` as expressed by `hfix`.
This is the final descent step in the theorem of Roquette and Lichtenbaum: cancel `c` by functions
and trivialize the resulting matrix cocycle by Hilbert's Theorem 90 (J.-P. Serre, *Local Fields*,
Chapter X, §1, Proposition 3). -/
theorem IsObstruction.isSplittingField {k F Kb L : Type} [Field k] [Field F] [Algebra k F]
    [Field Kb] [Algebra k Kb] [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L]
    [IsScalarTower Kb (Kb ⊗[k] F) L] [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb]
    (hfix : ∀ x : L, (∀ σ : Gal(Kb/k), extendConstants (E := F) (L := L) σ x = x) →
      ∃ y : F, inc (K := k) Kb L y = x)
    {hL : TauCeti.IsFunctionField Kb L} {B : TauCeti.Divisor Kb L} {g : Gal(Kb/k) → Lˣ}
    {c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ} (h : IsObstruction F hL B g c)
    {D : Type} [Ring D] [Algebra k D] [FiniteDimensional k D] [Algebra.IsCentral k D]
    [IsSimpleRing D] {n : ℕ} [NeZero n] (φ : Kb ⊗[k] D ≃ₐ[Kb] Matrix (Fin n) (Fin n) Kb)
    {A : Gal(Kb/k) → GL (Fin n) Kb} (hAloc : IsLocallyConstant A)
    (hA : ∀ σ τ, (A σ : Matrix (Fin n) (Fin n) Kb) * (A τ : Matrix (Fin n) (Fin n) Kb).map σ =
      (c (σ, τ) : Kb) • (A (σ * τ) : Matrix (Fin n) (Fin n) Kb))
    (hφ : ∀ σ (x : D), (A σ : Matrix (Fin n) (Fin n) Kb) * (φ (1 ⊗ₜ x)).map σ =
      φ (1 ⊗ₜ x) * A σ) :
    TauCeti.Algebra.IsSplittingField k D F := by
  let ι : Kb →+* L := algebraMap Kb L
  let ρ : Gal(Kb/k) → L ≃+* L := fun σ ↦ extendConstants (E := F) (L := L) σ
  have hρι (σ : Gal(Kb/k)) (M : Matrix (Fin n) (Fin n) Kb) :
      (M.map ι).map (ρ σ) = (M.map σ).map ι := by
    ext i j
    exact extendConstants_algebraMap_const σ (M i j)
  have hρ1 (x : L) : ρ 1 x = x := (ρ 1).injective (by
    rw [show ρ 1 (ρ 1 x) = ρ (1 * 1) x from (extendConstants_mul 1 1 x).symm, mul_one])
  -- the one-cocycle
  let A' (σ : Gal(Kb/k)) : Matrix (Fin n) (Fin n) L :=
    ((g σ)⁻¹ : Lˣ) • (A σ : Matrix (Fin n) (Fin n) Kb).map ι
  have hA'mul (σ τ) : A' (σ * τ) = A' σ * (A' τ).map (ρ σ) := by
    have h1 := congrArg (fun M ↦ M.map ι) (hA σ τ)
    simp only [Matrix.map_mul] at h1
    have h2 : (A' τ).map (ρ σ) = ((funAct F σ (g τ))⁻¹ : Lˣ) •
        ((A τ : Matrix (Fin n) (Fin n) Kb).map σ).map ι := by
      rw [← hρι, ← map_inv]
      ext i j
      exact map_mul (ρ σ) _ _
    have h3 : (((c (σ, τ) : Kb) • (A (σ * τ) : Matrix (Fin n) (Fin n) Kb)).map ι) =
        constL (L := L) (c (σ, τ)) • (A (σ * τ) : Matrix (Fin n) (Fin n) Kb).map ι := by
      ext i j
      exact map_mul ι _ _
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, h1, h3, smul_smul, smul_smul]
    simp only [A']
    congr 1
    rw [← mul_inv, h.mul_eq, mul_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hA'1 : A' 1 = 1 := by
    have h1 := hA'mul 1 1
    have h2 : (A' 1).map (ρ 1) = A' 1 := by
      ext i j
      exact hρ1 _
    rw [mul_one, h2] at h1
    have h3 : IsUnit (A' 1) :=
      (((A 1).isUnit.map ι.mapMatrix).smul ((g 1)⁻¹ : Lˣ))
    exact (h3.mul_left_cancel (by rw [mul_one, ← h1])).symm
  have hA'loc : IsLocallyConstant A' := by
    have h1 := (h.isLocallyConstant.prodMk hAloc).comp
      fun p : Lˣ × GL (Fin n) Kb ↦ (p.1⁻¹ : Lˣ) • (p.2 : Matrix (Fin n) (Fin n) Kb).map ι
    exact h1
  -- Hilbert's Theorem 90
  obtain ⟨E, hE, hEg⟩ := (krullTopology_mem_nhds_one_iff ..).mp
    ((IsLocallyConstant.iff_eventually_eq _).mp hA'loc 1)
  have hH (σ : Gal(Kb/k)) (hσ : ∀ z : L, (∀ h ∈ E.fixingSubgroup, ρ h z = z) → ρ σ z = z) :
      σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply (algebraMap Kb L).injective
    rw [← extendConstants_algebraMap_const (E := F) (L := L)]
    exact hσ _ fun h hh ↦ by
      simp only [ρ]
      rw [extendConstants_algebraMap_const, (E.mem_fixingSubgroup_iff h).mp hh x hx]
  have := finite_quotient_fixingSubgroup E
  obtain ⟨W, hW⟩ := exists_matrix_mul_map_eq_of_cocycle ρ
    (fun σ τ x ↦ extendConstants_mul σ τ x) E.fixingSubgroup hH A' hA'mul
    fun σ hσ ↦ (hEg hσ : A' σ = A' 1).trans hA'1
  -- `D` acts by invariant matrices in the new basis
  let ψ : D →+* Matrix (Fin n) (Fin n) L := ι.mapMatrix.comp ((φ : Kb ⊗[k] D →+* _).comp
    (Algebra.TensorProduct.includeRight : D →ₐ[k] Kb ⊗[k] D).toRingHom)
  let θ (x : D) : Matrix (Fin n) (Fin n) L :=
    ((W⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * ψ x * W
  have hψ (σ) (x : D) : A' σ * (ψ x).map (ρ σ) = ψ x * A' σ := by
    have h1 := congrArg (fun M ↦ M.map ι) (hφ σ x)
    simp only [Matrix.map_mul] at h1
    have h2 : (ψ x).map (ρ σ) = ((φ (1 ⊗ₜ x)).map σ).map ι := hρι σ _
    rw [h2]
    simp only [A', Matrix.smul_mul, Matrix.mul_smul]
    rw [h1]
    rfl
  have hθ (σ) (x : D) : (θ x).map (ρ σ) = θ x := by
    have h1 : (W : Matrix (Fin n) (Fin n) L) * (θ x).map (ρ σ) = ψ x * W := by
      have h2 : (W : Matrix (Fin n) (Fin n) L) * θ x = ψ x * W := by
        simp only [θ]
        rw [mul_assoc, ← mul_assoc (W : Matrix (Fin n) (Fin n) L), Units.mul_inv, one_mul]
      have h3 : ((W : Matrix (Fin n) (Fin n) L) * θ x).map (ρ σ) =
          (W : Matrix (Fin n) (Fin n) L).map (ρ σ) * (θ x).map (ρ σ) := Matrix.map_mul
      calc _ = A' σ * ((W : Matrix (Fin n) (Fin n) L) * θ x).map (ρ σ) := by
            rw [h3, ← mul_assoc, hW]
        _ = _ := by rw [h2, Matrix.map_mul, ← mul_assoc, hψ, mul_assoc, hW]
    calc _ = ((W⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) *
          ((W : Matrix (Fin n) (Fin n) L) * (θ x).map (ρ σ)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h1, ← mul_assoc]
  let j : F →+* L := inc (K := k) Kb L
  have hinj : Function.Injective j.mapMatrix (α := Matrix (Fin n) (Fin n) F) :=
    Matrix.map_injective j.injective
  have hex (x : D) : ∃ M : Matrix (Fin n) (Fin n) F, j.mapMatrix M = θ x := by
    choose M hM using fun i l ↦ hfix (θ x i l)
      fun σ ↦ congrFun (congrFun (hθ σ x) i) l
    exact ⟨Matrix.of M, Matrix.ext hM⟩
  choose f hf using hex
  have hθone : θ 1 = 1 := by
    simp only [θ, map_one, mul_one, Units.inv_mul]
  have hθmul (x y : D) : θ (x * y) = θ x * θ y := by
    simp only [θ, map_mul]
    calc _ = ((W⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * ψ x * 1 * ψ y * W := by
          rw [mul_one, mul_assoc _ (ψ x)]
      _ = _ := by rw [← Units.mul_inv W]; simp only [mul_assoc]
  have hθadd (x y : D) : θ (x + y) = θ x + θ y := by
    simp only [θ, map_add, mul_add, add_mul]
  have hjscalar (a : k) : j.mapMatrix (algebraMap k (Matrix (Fin n) (Fin n) F) a) =
      algebraMap L (Matrix (Fin n) (Fin n) L) (ι (algebraMap k Kb a)) := by
    ext i l
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply, apply_ite j, map_zero]
    exact if_congr Iff.rfl (inc_algebraMap a) rfl
  have hθscalar (a : k) : θ (algebraMap k D a) =
      algebraMap L (Matrix (Fin n) (Fin n) L) (ι (algebraMap k Kb a)) := by
    have h1 : ψ (algebraMap k D a) =
        algebraMap L (Matrix (Fin n) (Fin n) L) (ι (algebraMap k Kb a)) := by
      have h2 : φ (1 ⊗ₜ algebraMap k D a) = algebraMap Kb _ (algebraMap k Kb a) := by
        rw [← φ.commutes]
        congr 1
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      change (φ (1 ⊗ₜ algebraMap k D a)).map ι = _
      rw [h2]
      ext i l
      rw [Matrix.map_apply, Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply,
        apply_ite ι, map_zero]
      rfl
    simp only [θ]
    rw [h1, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]
  let f' : D →ₐ[k] Matrix (Fin n) (Fin n) F :=
    { toFun := f
      map_one' := hinj (by rw [hf, hθone, map_one])
      map_mul' := fun x y ↦ hinj (by rw [hf, hθmul, map_mul, hf, hf])
      map_zero' := hinj (by rw [hf, map_zero]; simp only [θ, map_zero, mul_zero, zero_mul])
      map_add' := fun x y ↦ hinj (by rw [hf, hθadd, map_add, hf, hf])
      commutes' := fun a ↦ hinj (by rw [hf, hθscalar, hjscalar]) }
  exact isSplittingField_of_algHom
    (TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix k D Kb φ) f'

end SectionConjecture.Standard
