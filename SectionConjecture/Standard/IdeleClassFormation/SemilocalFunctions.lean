import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.SIdeles
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The semilocal algebra `K̄ ⊗_ℚ F` as a ring of equivariant functions

Let `K̄` be an algebraic closure of a field `K` of characteristic zero, `F` a field of
characteristic zero, and suppose that `F ⊗_ℚ K ≅ ∏_i L_i` is a finite product of fields. For
`F = ℚ_p` or `ℝ` the `L_i` are the completions of `K` above that place of `ℚ`. Fix `K`-embeddings
`ι_i : K̄ → L̄_i`. They give maps `K̄ ⊗_ℚ F → L̄_i`, `a ⊗ b ↦ ι_i(a) b` (`semilocalPlace`).

`existsUnique_semilocal` says that `x ↦ (g ↦ (g • x)_i)_i` identifies `K̄ ⊗_ℚ F` with the families
of locally constant functions `c_i : Gal(K̄/K) → L̄_i` such that `c_i(σ g) = σ(c_i(g))` for `σ` in
the absolute Galois group of `L_i`. In other words `K̄ ⊗_ℚ F` is the product of the modules
coinduced from the decomposition groups. This is the limit over the finite layers `K'` of the
decompositions `K' ⊗_ℚ F = ∏_{w} K'_w`, on which the Galois group permutes the factors above each
place of `K` transitively.

The proof is direct. On a finite Galois layer `E/K` with basis `(b_j)`, an element
`∑_j b_j ⊗ l_j` of `E ⊗_K L_i` has the values `∑_j ι_i(g b_j) l_j`, and the square matrix
`(ι_i(g b_j))_{g,j}` is invertible by the linear independence of characters. So the coordinates
`l_j ∈ L̄_i` are determined by the function `c_i`, and its equivariance says that they are fixed by
the absolute Galois group of `L_i`.
-/

namespace SectionConjecture.Standard

open PartI
open scoped TensorProduct

section Matrix

variable {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E]

/-- For a basis `b` of `E/K` indexed by `Gal(E/K)`, the matrix `(ι(g b_j))_{g,j}` of conjugates is
invertible, by the linear independence of characters. -/
theorem isUnit_conjugates [Finite Gal(E/K)] [Fintype Gal(E/K)] [DecidableEq Gal(E/K)]
    {Ω : Type*} [Field Ω] [Algebra K Ω] (ι : E →ₐ[K] Ω) (b : Module.Basis Gal(E/K) K E) :
    IsUnit (Matrix.of fun g j : Gal(E/K) ↦ ι (g (b j))) := by
  rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
  intro v hv
  have hli : LinearIndependent Ω fun g : Gal(E/K) ↦
      (((ι.comp (g : E →ₐ[K] E) : E →ₐ[K] Ω) : E →* Ω) : E → Ω) := by
    refine (linearIndependent_monoidHom E Ω).comp
      (fun g : Gal(E/K) ↦ ((ι.comp (g : E →ₐ[K] E) : E →ₐ[K] Ω) : E →* Ω)) fun g h hgh ↦ ?_
    exact AlgEquiv.ext fun x ↦ ι.injective (DFunLike.congr_fun hgh x)
  refine Fintype.linearIndependent_iff.mp hli v ?_
  let T : E →ₗ[K] Ω := ∑ g : Gal(E/K), v g • (ι.comp (g : E →ₐ[K] E)).toLinearMap
  have hT : T = 0 := b.ext fun j ↦ by
    have h := congrFun hv j
    simpa [T, LinearMap.sum_apply] using h
  funext x
  have h := LinearMap.congr_fun hT x
  simpa [T, LinearMap.sum_apply] using h

end Matrix

section Semilocal

variable (K : Type) [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  [CharZero K] [CharZero Kb] (F : Type) [Field F] [CharZero F]

section Place

variable (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra F L]

/-- The map `K̄ ⊗_ℚ F → L̄`, `a ⊗ b ↦ ι(a) b`, given by a `K`-embedding `ι : K̄ → L̄`. -/
noncomputable def semilocalPlace (ι : Kb →ₐ[K] AlgebraicClosure L) :
    Kb ⊗[ℚ] F →ₐ[ℚ] AlgebraicClosure L :=
  Algebra.TensorProduct.lift ι.toRingHom.toRatAlgHom
    (algebraMap F (AlgebraicClosure L)).toRatAlgHom fun _ _ ↦ Commute.all _ _

variable {L}

omit [IsAlgClosure K Kb] [CharZero K] in
theorem semilocalPlace_tmul (ι : Kb →ₐ[K] AlgebraicClosure L) (a : Kb) (b : F) :
    semilocalPlace K F L ι (a ⊗ₜ b) = ι a * algebraMap F (AlgebraicClosure L) b := by
  simp only [semilocalPlace, Algebra.TensorProduct.lift_tmul, RingHom.toRatAlgHom_apply]
  rfl

omit [CharZero K] in
theorem semilocalPlace_tensorGal (ι : Kb →ₐ[K] AlgebraicClosure L)
    (σ : Gal(AlgebraicClosure L/L)) (y : Kb ⊗[ℚ] F) :
    semilocalPlace K F L ι (tensorGal K F (decompHom ι σ) y) =
      σ (semilocalPlace K F L ι y) := by
  induction y with
  | add y z hy hz => simp only [_root_.map_add, hy, hz]
  | tmul a b =>
    rw [tensorGal_tmul, semilocalPlace_tmul, semilocalPlace_tmul, map_mul,
      IsScalarTower.algebraMap_apply F L (AlgebraicClosure L), AlgEquiv.commutes]
    exact congrArg (· * _) (decompHom_spec ι σ a)

end Place

/-- The base ring `F ⊗_ℚ K` inside `K̄ ⊗_ℚ F`. -/
noncomputable def semilocalBase : F ⊗[ℚ] K →ₐ[ℚ] Kb ⊗[ℚ] F :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeRight
    (Algebra.TensorProduct.includeLeft.comp (algebraMap K Kb).toRatAlgHom)
    fun _ _ ↦ Commute.all _ _

omit [IsAlgClosure K Kb] in
theorem semilocalBase_tmul (b : F) (a : K) :
    semilocalBase K (Kb := Kb) F (b ⊗ₜ a) = algebraMap K Kb a ⊗ₜ b := by
  simp [semilocalBase]

omit [IsAlgClosure K Kb] in
/-- The Galois group acts trivially on the base ring. -/
theorem tensorGal_semilocalBase (g : Gal(Kb/K)) (z : F ⊗[ℚ] K) :
    tensorGal K F g (semilocalBase K (Kb := Kb) F z) = semilocalBase K F z := by
  induction z with
  | add y z hy hz => simp only [_root_.map_add, hy, hz]
  | tmul b a => rw [semilocalBase_tmul, tensorGal_tmul, AlgEquiv.commutes]

/-- An element `∑_j b_j z_j` with `b_j ∈ K̄` and `z_j ∈ F ⊗_ℚ K`. -/
noncomputable def semilocalSum {J : Type*} [Fintype J] (b : J → Kb) (z : J → F ⊗[ℚ] K) :
    Kb ⊗[ℚ] F :=
  ∑ j, (b j ⊗ₜ[ℚ] (1 : F)) * semilocalBase K F (z j)

variable {F}

/-- Every element of `K̄ ⊗_ℚ F` has the form `∑_j b_j z_j` for a basis `(b_j)` of a finite Galois
extension `E` of `K`, which can be taken to contain a given one. -/
theorem exists_eq_semilocalSum (x : Kb ⊗[ℚ] F) :
    ∃ (E : FiniteGaloisIntermediateField K Kb),
      ∀ {J : Type} [Fintype J] (b : Module.Basis J K E),
        ∃ z : J → F ⊗[ℚ] K, x = semilocalSum K F (fun j ↦ (b j : Kb)) z := by
  have : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  obtain ⟨t, rfl⟩ := TensorProduct.exists_finset x
  classical
  let s : Finset Kb := t.image Prod.fst
  refine ⟨FiniteGaloisIntermediateField.adjoin K (s : Set Kb), fun {J} _ b ↦ ?_⟩
  have hmem (i : Kb × F) (hi : i ∈ t) :
      i.1 ∈ (FiniteGaloisIntermediateField.adjoin K (s : Set Kb) : IntermediateField K Kb) :=
    FiniteGaloisIntermediateField.subset_adjoin K _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  refine ⟨fun j ↦ ∑ i ∈ t.attach, i.1.2 ⊗ₜ b.repr ⟨i.1.1, hmem _ i.2⟩ j, ?_⟩
  simp only [semilocalSum, _root_.map_sum, Finset.mul_sum, semilocalBase_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [Finset.sum_comm, ← Finset.sum_attach t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.sum_tmul]
  congr 1
  have h := congrArg (algebraMap _ Kb) (b.sum_repr ⟨i.1.1, hmem _ i.2⟩)
  rw [_root_.map_sum] at h
  refine h.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Algebra.smul_def, map_mul, mul_comm]
  rfl

variable {I : Type} [Finite I] (Lw : I → Type) [∀ i, Field (Lw i)] [∀ i, CharZero (Lw i)]
  [∀ i, Algebra K (Lw i)] [∀ i, Algebra F (Lw i)]

omit [IsAlgClosure K Kb] in
/-- The value of `∑_j b_j z_j` at the place `ι ∘ g` is `∑_j ι(g b_j) z_j`. -/
theorem semilocalPlace_semilocalSum (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra F L]
    (ι : Kb →ₐ[K] AlgebraicClosure L) (g : Gal(Kb/K)) {J : Type*} [Fintype J] (b : J → Kb)
    (z : J → F ⊗[ℚ] K) :
    semilocalPlace K F L ι (tensorGal K F g (semilocalSum K F b z)) =
      ∑ j, ι (g (b j)) * algebraMap L (AlgebraicClosure L)
        (Algebra.TensorProduct.productMap (algebraMap F L).toRatAlgHom
          (algebraMap K L).toRatAlgHom (z j)) := by
  have hbase (z : F ⊗[ℚ] K) : semilocalPlace K F L ι (semilocalBase K F z) =
      algebraMap L (AlgebraicClosure L)
        (Algebra.TensorProduct.productMap (algebraMap F L).toRatAlgHom
          (algebraMap K L).toRatAlgHom z) := by
    induction z with
    | add y z hy hz => simp only [_root_.map_add, hy, hz]
    | tmul b a =>
      rw [semilocalBase_tmul, semilocalPlace_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        map_mul, AlgHom.commutes, mul_comm, IsScalarTower.algebraMap_apply F L (AlgebraicClosure L),
        IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  simp only [semilocalSum, _root_.map_sum, map_mul, tensorGal_semilocalBase, hbase, tensorGal_tmul,
    semilocalPlace_tmul, map_one, mul_one]

/-- **`K̄ ⊗_ℚ F` is a product of coinduced modules.** Suppose that `F ⊗_ℚ K ≅ ∏_i L_i` (`hL`) for
finitely many fields `L_i`, with `K`-embeddings `ι i : K̄ → L̄_i`. For every family of locally
constant functions `c i : Gal(K̄/K) → L̄_i` with `c i (σ g) = σ (c i g)` for `σ` in the absolute
Galois group of `L_i`, there is exactly one `x ∈ K̄ ⊗_ℚ F` such that `c i g` is the value of
`g • x` at the place `ι i`, for all `i` and `g`. -/
theorem existsUnique_semilocal
    (hL : Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap F (Lw i)).toRatAlgHom
        (algebraMap K (Lw i)).toRatAlgHom))
    (ι : ∀ i, Kb →ₐ[K] AlgebraicClosure (Lw i))
    (c : ∀ i, Gal(Kb/K) → AlgebraicClosure (Lw i)) (hc : ∀ i, IsLocallyConstant (c i))
    (hσ : ∀ i (σ : Field.absoluteGaloisGroup (Lw i)) g, c i (decompHom (ι i) σ * g) =
      DFunLike.coe (F := Gal(AlgebraicClosure (Lw i)/Lw i)) σ (c i g)) :
    ∃! x : Kb ⊗[ℚ] F, ∀ i g,
      semilocalPlace K F (Lw i) (ι i) (tensorGal K F g x) = c i g := by
  classical
  have : IsGalois K Kb := IsAlgClosure.isGalois K Kb
  -- A basis of a finite Galois layer indexed by its Galois group.
  have hbasis (E : FiniteGaloisIntermediateField K Kb) : Nonempty (Module.Basis Gal(E/K) K E) := by
    refine ⟨(Module.finBasis K E).reindex (Fintype.equivOfCardEq ?_)⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have hlift (E : FiniteGaloisIntermediateField K Kb) (h : Gal(E/K)) :
      ∃ g : Gal(Kb/K), ∀ x : E, g (x : Kb) = ((h x : E) : Kb) := by
    obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) Kb h
    exact ⟨g, fun x ↦ by
      rw [← hg]; exact (AlgEquiv.restrictNormal_commutes g E x).symm⟩
  -- the matrix of conjugates
  let A (E : FiniteGaloisIntermediateField K Kb) (b : Module.Basis Gal(E/K) K E) (i : I) :
      Matrix Gal(E/K) Gal(E/K) (AlgebraicClosure (Lw i)) :=
    Matrix.of fun h j ↦ ι i ((h (b j) : E) : Kb)
  have hA (E : FiniteGaloisIntermediateField K Kb) (b : Module.Basis Gal(E/K) K E) (i : I) :
      IsUnit (A E b i) :=
    isUnit_conjugates ((ι i).comp E.toIntermediateField.val) b
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy ↦ ?_
  · -- Choose a layer on which all the functions are defined.
    have hU : IsOpen (⋂ i, (TauCeti.rightTranslationStabilizer (c i) : Set Gal(Kb/K))) :=
      isOpen_iInter_of_finite fun i ↦ TauCeti.isOpen_rightTranslationStabilizer (hc i)
    obtain ⟨E, hE⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
      (hU.mem_nhds (Set.mem_iInter.mpr fun i ↦ one_mem _))
    have hcE (i : I) (g g' : Gal(Kb/K)) (h : ∀ x : E, g (x : Kb) = g' (x : Kb)) :
        c i g = c i g' := by
      have hm : g⁻¹ * g' ∈ E.toIntermediateField.fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ by
          rw [AlgEquiv.mul_apply, ← h ⟨x, hx⟩, ← AlgEquiv.mul_apply, inv_mul_cancel]
          rfl
      have := TauCeti.mem_rightTranslationStabilizer.mp (Set.mem_iInter.mp (hE hm) i) g
      rw [← this, mul_inv_cancel_left]
    obtain ⟨b⟩ := hbasis E
    choose s hs using hlift E
    let l (i : I) : Gal(E/K) → AlgebraicClosure (Lw i) :=
      Matrix.mulVec (A E b i)⁻¹ fun h ↦ c i (s h)
    have hl (i : I) (g : Gal(Kb/K)) : ∑ j, ι i (g (b j : Kb)) * l i j = c i g := by
      have h := congrFun (show Matrix.mulVec (A E b i) (l i) = fun h ↦ c i (s h) by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp (hA E b i)), Matrix.one_mulVec])
        (AlgEquiv.restrictNormalHom E g)
      have hg (x : E) : ((AlgEquiv.restrictNormalHom E g x : E) : Kb) = g (x : Kb) :=
        AlgEquiv.restrictNormal_commutes g E x
      rw [hcE i g _ fun x ↦ (hg x).symm.trans (hs _ x).symm, ← h]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hg]; rfl
    -- The coordinates are fixed by the local Galois groups.
    have hfix (i : I) (σ : Gal(AlgebraicClosure (Lw i)/Lw i)) (j) : σ (l i j) = l i j := by
      have hinj := Matrix.mulVec_injective_of_isUnit (hA E b i)
      refine congrFun (hinj (a₁ := fun j ↦ σ (l i j)) (a₂ := l i) (funext fun h ↦ ?_)) j
      have h1 := hl i ((decompHom (ι i) σ)⁻¹ * s h)
      have h2 := congrArg σ h1
      rw [_root_.map_sum] at h2
      have h3 : σ (c i ((decompHom (ι i) σ)⁻¹ * s h)) = c i (s h) :=
        (hσ i σ _).symm.trans (by rw [mul_inv_cancel_left])
      have h4 (y : Kb) : σ (ι i (((decompHom (ι i) σ)⁻¹ * s h) y)) = ι i (s h y) := by
        refine (decompHom_spec (ι i) σ _).symm.trans ?_
        rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
      calc ∑ j, ι i ((h (b j) : E) : Kb) * σ (l i j)
          = ∑ j, σ (ι i (((decompHom (ι i) σ)⁻¹ * s h) (b j)) * l i j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, h4, hs]
        _ = c i (s h) := h2.trans h3
        _ = ∑ j, ι i ((h (b j) : E) : Kb) * l i j :=
            (hl i (s h)).symm.trans (Finset.sum_congr rfl fun j _ ↦ by rw [hs])
    have hmem (i : I) (j) : ∃ a : Lw i, algebraMap (Lw i) (AlgebraicClosure (Lw i)) a = l i j :=
      IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (l i j)).mpr
        fun σ ↦ hfix i σ j)
    choose a ha using hmem
    choose z hz using fun j ↦ hL.surjective fun i ↦ a i j
    refine ⟨semilocalSum K F (fun j ↦ (b j : Kb)) z, fun i g ↦ ?_⟩
    rw [semilocalPlace_semilocalSum, ← hl i g]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← ha i j, ← congrFun (hz j) i]
    rfl
  · rw [← sub_eq_zero]
    have h0 (i g) : semilocalPlace K F (Lw i) (ι i) (tensorGal K F g (x - y)) = 0 := by
      rw [map_sub, map_sub, hx, hy, sub_self]
    generalize x - y = w at h0
    obtain ⟨E, hE⟩ := exists_eq_semilocalSum K w
    obtain ⟨b⟩ := hbasis E
    obtain ⟨z, rfl⟩ := hE b
    have hz (j) : z j = 0 := by
      refine hL.injective (funext fun i ↦ ?_)
      apply (algebraMap (Lw i) (AlgebraicClosure (Lw i))).injective
      have hinj := Matrix.mulVec_injective_of_isUnit (hA E b i)
      have := congrFun (hinj (a₁ := fun j ↦ algebraMap (Lw i) (AlgebraicClosure (Lw i))
        (Algebra.TensorProduct.productMap (algebraMap F (Lw i)).toRatAlgHom
          (algebraMap K (Lw i)).toRatAlgHom (z j))) (a₂ := 0) (funext fun h ↦ ?_)) j
      · refine this.trans ?_
        rw [map_zero]
        exact (map_zero _).symm
      · obtain ⟨g, hg⟩ := hlift E h
        have h1 := h0 i g
        rw [semilocalPlace_semilocalSum] at h1
        rw [Matrix.mulVec_zero]
        refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h1
        rw [hg]
        rfl
    simp [semilocalSum, hz]

end Semilocal

end SectionConjecture.Standard
