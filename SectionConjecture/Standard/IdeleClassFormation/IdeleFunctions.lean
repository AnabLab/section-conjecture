import SectionConjecture.Standard.IdeleClassFormation.SemilocalFunctions
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# `S`-idèles as families of equivariant functions

Let `K` be a number field, `S` a finite set of rational primes and `J_S` the `S`-idèles of `K_S`
(`Standard/SIdeles.lean`), the units of `∏_{p ∈ S} (K_S ⊗_ℚ ℚ_p) × (K_S ⊗_ℚ ℝ)`. The archimedean
completions of `K` are the residue fields `ArchField K w` of the finite reduced ring `ℝ ⊗_ℚ K`
(`bijective_archField`).

`existsUnique_ideles` identifies `J_S` with the families of locally constant functions from `G_S` to
the multiplicative groups `L̄_vˣ`, one for each place `v` of `K` above `S ∪ {∞}`, which are
equivariant for the decomposition group of `v`. This is the description of the idèles as a product
of modules coinduced from the decomposition groups, J. Neukirch, A. Schmidt, K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, Chapter VIII, §1 and (8.5.5), in the limit
over the finite layers of `K_S`.
-/

namespace SectionConjecture.Standard

open PartI TauCeti
open scoped TensorProduct

section Archimedean

variable (K : Type) [Field K] [NumberField K]

/-- The archimedean completion of `K` given by a maximal ideal `w` of `ℝ ⊗_ℚ K`: the residue
field. -/
def ArchField (w : MaximalSpectrum (ℝ ⊗[ℚ] K)) : Type :=
  (ℝ ⊗[ℚ] K) ⧸ w.asIdeal

variable (w : MaximalSpectrum (ℝ ⊗[ℚ] K))

noncomputable instance : Field (ArchField K w) :=
  letI := Ideal.Quotient.field w.asIdeal
  inferInstanceAs (Field ((ℝ ⊗[ℚ] K) ⧸ w.asIdeal))

/-- The quotient map `ℝ ⊗_ℚ K → K_w`. -/
noncomputable def ArchField.mk : ℝ ⊗[ℚ] K →+* ArchField K w :=
  Ideal.Quotient.mk w.asIdeal

noncomputable instance : Algebra ℝ (ArchField K w) :=
  ((ArchField.mk K w).comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra

noncomputable instance : Algebra K (ArchField K w) :=
  ((ArchField.mk K w).comp
    (Algebra.TensorProduct.includeRight : K →ₐ[ℚ] ℝ ⊗[ℚ] K).toRingHom).toAlgebra

instance : CharZero (ArchField K w) :=
  charZero_of_injective_algebraMap (algebraMap ℝ (ArchField K w)).injective

instance : FiniteDimensional ℝ (ArchField K w) := by
  let f : ℝ ⊗[ℚ] K →ₗ[ℝ] ArchField K w :=
    { toFun := ArchField.mk K w
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_def, map_mul, RingHom.id_apply, Algebra.smul_def]
        rfl }
  exact Module.Finite.of_surjective f Ideal.Quotient.mk_surjective

instance : IsArtinianRing (ℝ ⊗[ℚ] K) :=
  isArtinian_of_tower ℝ inferInstance

/-- `ℝ ⊗_ℚ K` is the product of the archimedean completions of `K`. -/
theorem bijective_archField :
    Function.Bijective (AlgHom.pi fun w : MaximalSpectrum (ℝ ⊗[ℚ] K) ↦
      Algebra.TensorProduct.productMap (algebraMap ℝ (ArchField K w)).toRatAlgHom
        (algebraMap K (ArchField K w)).toRatAlgHom) := by
  have : Algebra.FormallyUnramified ℚ K := Algebra.FormallyUnramified.of_isSeparable ℚ K
  have : IsReduced (ℝ ⊗[ℚ] K) := Algebra.FormallyUnramified.isReduced_of_field ℝ (ℝ ⊗[ℚ] K)
  refine (congrArg Function.Bijective (funext fun x ↦ funext fun w ↦ ?_)).mpr
    (IsArtinianRing.equivPi (ℝ ⊗[ℚ] K)).bijective
  change Algebra.TensorProduct.productMap (algebraMap ℝ (ArchField K w)).toRatAlgHom
    (algebraMap K (ArchField K w)).toRatAlgHom x = ArchField.mk K w x
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r a =>
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    change ArchField.mk K w (r ⊗ₜ 1) * ArchField.mk K w (1 ⊗ₜ a) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- The absolute Galois group of an archimedean completion has order `1` or `2`. -/
theorem natCard_absoluteGaloisGroup_archField_dvd :
    Nat.card (Field.absoluteGaloisGroup (ArchField K w)) ∣ 2 := by
  let L := ArchField K w
  have : Algebra.IsAlgebraic ℝ (AlgebraicClosure L) := Algebra.IsAlgebraic.trans ℝ L _
  have : IsAlgClosure ℝ (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[ℝ] ℂ := IsAlgClosure.equiv ℝ _ _
  have h2 : Module.finrank ℝ (AlgebraicClosure L) = 2 :=
    e.toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex
  have hm := Module.finrank_mul_finrank ℝ L (AlgebraicClosure L)
  have : FiniteDimensional ℝ (AlgebraicClosure L) := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional L (AlgebraicClosure L) := FiniteDimensional.right ℝ L _
  have hc : Nat.card (Field.absoluteGaloisGroup L) = Module.finrank L (AlgebraicClosure L) :=
    IsGalois.card_aut_eq_finrank L (AlgebraicClosure L)
  rw [hc]
  exact ⟨_, (hm.trans h2).symm.trans (mul_comm _ _)⟩

end Archimedean

section Ideles

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] (S : Finset ℕ)

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter_prime_ideleFunctions (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

variable (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
  [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
  [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]

variable {K Kb I Lw}

/-- The ring `∏_{p ∈ S} (K̄ ⊗_ℚ ℚ_p) × (K̄ ⊗_ℚ ℝ)` as the ring of families of equivariant functions
on `Gal(K̄/K)`, indexed by the places of `K` above `S ∪ {∞}`. -/
theorem existsUnique_sAdeles
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w))
    (c : ∀ p i, Gal(Kb/K) → AlgebraicClosure (Lw p i)) (hc : ∀ p i, IsLocallyConstant (c p i))
    (hcσ : ∀ p i (σ : Gal(AlgebraicClosure (Lw p i)/Lw p i)) g,
      c p i (decompHom (ι p i) σ * g) = σ (c p i g))
    (d : ∀ w, Gal(Kb/K) → AlgebraicClosure (ArchField K w)) (hd : ∀ w, IsLocallyConstant (d w))
    (hdσ : ∀ w (σ : Gal(AlgebraicClosure (ArchField K w)/ArchField K w)) g,
      d w (decompHom (κ w) σ * g) = σ (d w g)) :
    ∃! x : SAdeleRing Kb S,
      (∀ (p : S.filter Nat.Prime) i (g : Gal(Kb/K)),
        semilocalPlace K ℚ_[p] (Lw p i) (ι p i) ((g • x : SAdeleRing Kb S).1 p) = c p i g) ∧
      ∀ w (g : Gal(Kb/K)),
        semilocalPlace K ℝ (ArchField K w) (κ w) (g • x : SAdeleRing Kb S).2 = d w g := by
  choose x hx hx' using fun p ↦
    existsUnique_semilocal K (Lw p) (hL p) (ι p) (c p) (hc p) (hcσ p)
  obtain ⟨y, hy, hy'⟩ := existsUnique_semilocal K (ArchField K) (bijective_archField K) κ d hd hdσ
  exact ⟨(x, y), ⟨fun p i g ↦ hx p i g, fun w g ↦ hy w g⟩, fun z hz ↦
    Prod.ext (funext fun p ↦ hx' p _ fun i g ↦ hz.1 p i g) (hy' _ fun w g ↦ hz.2 w g)⟩

local instance isAlgebraic_ideleFunctions : Algebra.IsAlgebraic K Kb := IsAlgClosure.isAlgebraic

/-- **`J_S` is a product of coinduced modules.** Let `L_{p,i}` be the completions of `K` above the
primes `p ∈ S` (`hL`), with `K`-embeddings `ι p i : K̄ → L̄_{p,i}`, and let `κ w : K̄ → K̄_w` be
`K`-embeddings for the archimedean completions. For every family of locally constant functions
`c p i : G_S → L̄_{p,i}ˣ` and `d w : G_S → K̄_wˣ`, equivariant for the absolute local Galois groups,
there is exactly one `x ∈ J_S` such that `g • x` has the components `c p i g` and `d w g`, for all
`g ∈ G_S`. -/
theorem existsUnique_ideles
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i))
    (κ : ∀ w, Kb →ₐ[K] AlgebraicClosure (ArchField K w))
    (c : ∀ p i, GalS K Kb S → AlgebraicClosure (Lw p i)) (hc : ∀ p i, IsLocallyConstant (c p i))
    (hcσ : ∀ p i (σ : Gal(AlgebraicClosure (Lw p i)/Lw p i)) g,
      c p i (decompHomS (ι p i) (S : Set ℕ) σ * g) = σ (c p i g)) (hc0 : ∀ p i g, c p i g ≠ 0)
    (d : ∀ w, GalS K Kb S → AlgebraicClosure (ArchField K w)) (hd : ∀ w, IsLocallyConstant (d w))
    (hdσ : ∀ w (σ : Gal(AlgebraicClosure (ArchField K w)/ArchField K w)) g,
      d w (decompHomS (κ w) (S : Set ℕ) σ * g) = σ (d w g)) (hd0 : ∀ w g, d w g ≠ 0) :
    ∃! x : FixedPoints.addSubgroup (ramKernel K Kb S) (IdeleCoeff Kb S),
      (∀ (p : S.filter Nat.Prime) i (g : GalS K Kb S), semilocalPlace K ℚ_[p] (Lw p i) (ι p i)
        ((Additive.toMul (g • x : FixedPoints.addSubgroup _ _).val :
          (SAdeleRing Kb S)ˣ).val.1 p) = c p i g) ∧
      ∀ w (g : GalS K Kb S), semilocalPlace K ℝ (ArchField K w) (κ w)
        (Additive.toMul (g • x : FixedPoints.addSubgroup _ _).val :
          (SAdeleRing Kb S)ˣ).val.2 = d w g := by
  let q : Gal(Kb/K) → GalS K Kb S := QuotientGroup.mk
  have hq : Continuous q := continuous_quot_mk
  obtain ⟨u, hu, hu'⟩ := existsUnique_sAdeles S hL ι κ (fun p i ↦ c p i ∘ q)
    (fun p i ↦ (hc p i).comp_continuous hq) (fun p i σ g ↦ hcσ p i σ (q g)) (fun w ↦ d w ∘ q)
    (fun w ↦ (hd w).comp_continuous hq) (fun w σ g ↦ hdσ w σ (q g))
  obtain ⟨v, hv, -⟩ := existsUnique_sAdeles S hL ι κ (fun p i g ↦ (c p i (q g))⁻¹)
    (fun p i ↦ ((hc p i).comp_continuous hq).comp (·⁻¹))
    (fun p i σ g ↦ (congrArg (·⁻¹) (hcσ p i σ (q g))).trans (map_inv₀ σ _).symm)
    (fun w g ↦ (d w (q g))⁻¹) (fun w ↦ ((hd w).comp_continuous hq).comp (·⁻¹))
    (fun w σ g ↦ (congrArg (·⁻¹) (hdσ w σ (q g))).trans (map_inv₀ σ _).symm)
  have huv : u * v = 1 := by
    refine (existsUnique_sAdeles S hL ι κ (fun _ _ _ ↦ 1) (fun _ _ ↦ IsLocallyConstant.const 1)
      (fun _ _ σ _ ↦ (map_one σ).symm) (fun _ _ ↦ 1) (fun _ ↦ IsLocallyConstant.const 1)
      (fun _ σ _ ↦ (map_one σ).symm)).unique ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩
      ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩
    · rw [smul_mul']
      exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) (hu.1 p i g) (hv.1 p i g)).trans
        (mul_inv_cancel₀ (hc0 p i _)))
    · rw [smul_mul']
      exact (map_mul _ _ _).trans ((congrArg₂ (· * ·) (hu.2 w g) (hv.2 w g)).trans
        (mul_inv_cancel₀ (hd0 w _)))
    · rw [smul_one]
      exact map_one _
    · rw [smul_one]
      exact map_one _
  let U : (SAdeleRing Kb S)ˣ := ⟨u, v, huv, (mul_comm v u).trans huv⟩
  let Y : IdeleCoeff Kb S := Additive.ofMul U
  have hfix (n : ramKernel K Kb S) : n • Y = Y := by
    refine Additive.toMul.injective (Units.ext (hu' ((n : Gal(Kb/K)) • u) ?_))
    have hn (g : Gal(Kb/K)) : q (g * n) = q g := QuotientGroup.mk_mul_of_mem g n.2
    refine ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩
    · rw [← mul_smul]
      exact (hu.1 p i (g * n)).trans (congrArg (c p i) (hn g))
    · rw [← mul_smul]
      exact (hu.2 w (g * n)).trans (congrArg (d w) (hn g))
  refine ⟨⟨Y, hfix⟩, ⟨fun p i g ↦ ?_, fun w g ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact hu.1 p i g
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact hu.2 w g
  · refine Subtype.ext (Additive.toMul.injective (Units.ext (hu' _ ?_)))
    exact ⟨fun p i g ↦ hx.1 p i (q g), fun w g ↦ hx.2 w (q g)⟩

end Ideles

end SectionConjecture.Standard
