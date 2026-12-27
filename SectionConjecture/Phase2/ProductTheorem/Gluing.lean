import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nullstellensatz
import OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain
import StacksFrontier.RingTheory.CohenMacaulay.Locus
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Subvarieties that are products

Step 6 of the proof of the product theorem used in §8 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026, `08-cut.tex`, `eq:cut-product-threshold`). This is the geometric part.

Let `p` be a prime of a polynomial ring over an algebraically closed field, and divide the
variables into two sets. If the transcendence degree modulo `p` is the sum of those of the two
sets of variables, the zero locus of `p` is the product of the closures of its two projections:
the tensor product of the two coordinate rings is a domain of the same dimension as the
coordinate ring of the zero locus (`piecewise_mem_zeroLocus`).

The matroid of algebraic independence modulo `p` lives on the set of variables. This file also
contains the dimension formula for it (`height_add_card`).
-/

open MvPolynomial
open OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain.Construction
open scoped TensorProduct nonZeroDivisors

namespace SectionConjecture.Phase2.ProductTheorem

variable {k ι : Type} [Field k] [Finite ι] (p : Ideal (MvPolynomial ι k)) [p.IsPrime]

/-- The class of a variable modulo `p`. -/
noncomputable def var (i : ι) : MvPolynomial ι k ⧸ p := Ideal.Quotient.mk p (X i)

/-- The matroid of algebraic independence modulo `p` on the set of variables. -/
noncomputable def varMatroid : Matroid ι :=
  (AlgebraicIndependent.matroid k (MvPolynomial ι k ⧸ p)).comap (var p)

omit [Finite ι] in
theorem varMatroid_ground : (varMatroid p).E = Set.univ := rfl

omit [Finite ι] [p.IsPrime] in
theorem adjoin_range_var : Algebra.adjoin k (Set.range (var p)) = ⊤ := by
  have h : Set.range (var p) = Ideal.Quotient.mkₐ k p '' Set.range X := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top,
    AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective k p

omit [Finite ι] in
theorem algebraicIndependent_of_indep {B : Set ι} (hB : (varMatroid p).Indep B) :
    AlgebraicIndependent k fun i : B => var p i := by
  obtain ⟨h, hinj⟩ := Matroid.comap_indep_iff.mp hB
  rw [AlgebraicIndependent.matroid_indep_iff] at h
  exact AlgebraicIndependent.comp h (fun i : B => ⟨var p i, i, i.2, rfl⟩) fun i j hij =>
    Subtype.ext (hinj i.2 j.2 (congrArg Subtype.val hij))

omit [Finite ι] in
theorem isAlgebraic_of_isBase {B : Set ι} (hB : (varMatroid p).IsBase B) (v : ι) :
    IsAlgebraic (Algebra.adjoin k (var p '' B)) (var p v) := by
  have h := hB.isBasis_ground
  rw [varMatroid_ground] at h
  exact (AlgebraicIndependent.matroid_isBasis_iff.mp (Matroid.comap_isBasis_iff.mp h).1).2.2 _
    ⟨v, Set.mem_univ v, rfl⟩

omit [Finite ι] in
theorem isTranscendenceBasis_of_isBase {B : Set ι} (hB : (varMatroid p).IsBase B) :
    IsTranscendenceBasis k fun i : B => var p i := by
  refine (algebraicIndependent_of_indep p hB.indep).isTranscendenceBasis_iff_isAlgebraic.mpr
    ⟨fun a => ?_⟩
  have h := hB.isBasis_ground
  rw [varMatroid_ground] at h
  have hr : Set.range (fun i : B => var p i) = var p '' B := by
    rw [Set.image_eq_range]
  rw [hr, AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis
    (Matroid.comap_isBasis_iff.mp h).1, Set.image_univ]
  have ha : a ∈ Algebra.adjoin k (Set.range (var p)) := adjoin_range_var p ▸ Algebra.mem_top
  exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range (var p)))

/-- The dimension of `k[X] ⧸ p` is the number of variables in a base of the matroid. -/
theorem ringKrullDim_quotient_eq_card {B : Finset ι} (hB : (varMatroid p).IsBase B) :
    ringKrullDim (MvPolynomial ι k ⧸ p) = B.card := by
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k,
    ← (isTranscendenceBasis_of_isBase p hB).cardinalMk_eq_trdeg]
  simp

omit [Finite ι] in
/-- The dimension formula, in terms of a set of variables that is a transcendence basis. -/
theorem height_add_card [Fintype ι] {B : Finset ι} (hB : (varMatroid p).IsBase B) :
    p.height + B.card = Fintype.card ι := by
  obtain ⟨m₀, hm₀, hle₀⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top ‹_›)
  have hne : {m : Ideal (MvPolynomial ι k) | m.IsMaximal ∧ p ≤ m}.Nonempty := ⟨m₀, hm₀, hle₀⟩
  have hiInf : (⨅ m ∈ {m : Ideal (MvPolynomial ι k) | m.IsMaximal ∧ p ≤ m},
      (m.height : WithBot ℕ∞)) = ((Nat.card ι : ℕ∞) : WithBot ℕ∞) :=
    (iInf_congr fun m => iInf_congr fun hm => by
      have := hm.1
      rw [MvPolynomial.height_eq_natCard_of_isMaximal]).trans (biInf_const hne)
  have h := (PrimeSpectrum.localKrullDim_eq_iSup_irreducibleComponents_and_eq_iInf_height k
    (⟨p, ‹_›⟩ : PrimeSpectrum (MvPolynomial ι k))).2
  rw [PrimeSpectrum.localKrullDim_eq_height_add_trdeg_residueField k
    (⟨p, ‹_›⟩ : PrimeSpectrum (MvPolynomial ι k)), hiInf] at h
  have htr : Cardinal.toENat (Algebra.trdeg k p.ResidueField) = B.card := by
    have : FaithfulSMul (MvPolynomial ι k ⧸ p) p.ResidueField :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr
        (IsFractionRing.injective (MvPolynomial ι k ⧸ p) p.ResidueField)
    have : Algebra.IsAlgebraic (MvPolynomial ι k ⧸ p) p.ResidueField :=
      IsLocalization.isAlgebraic _ (MvPolynomial ι k ⧸ p)⁰
    have h1 := _root_.trdeg_add_eq k (MvPolynomial ι k ⧸ p) (A := p.ResidueField)
    rw [_root_.trdeg_eq_zero (R := MvPolynomial ι k ⧸ p), add_zero] at h1
    rw [← h1, ← (isTranscendenceBasis_of_isBase p hB).cardinalMk_eq_trdeg]
    simp
  rw [htr, Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-- The subalgebra of `k[X] ⧸ p` generated by the variables in `S` has dimension at most
the size of a basis of `S` in the matroid. -/
theorem ringKrullDim_adjoin_le {S : Set ι} {I : Set ι} (hI : (varMatroid p).IsBasis I S) :
    ringKrullDim (Algebra.adjoin k (var p '' S)) ≤ I.ncard := by
  let K := MvPolynomial ι k ⧸ p
  let K₁ := Algebra.adjoin k (var p '' S)
  have hfin : Algebra.FiniteType k K₁ :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.toFinite _, rfl⟩)
  let G : Set K₁ := Subtype.val ⁻¹' (var p '' S)
  have hG : Algebra.adjoin k G = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have : Algebra.IsAlgebraic (Algebra.adjoin k G) K₁ := ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, hG ▸ Algebra.mem_top⟩ : Algebra.adjoin k G)⟩
  obtain ⟨t, htG, ht⟩ := exists_isTranscendenceBasis_subset (R := k) G
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg k, ← ht.cardinalMk_eq_trdeg]
  have hind : (AlgebraicIndependent.matroid k K).Indep (Subtype.val '' t) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    have h1 : AlgebraicIndependent k fun a : t => (a.1 : K) :=
      ht.1.map' (f := K₁.val) Subtype.val_injective
    let e := Equiv.Set.image (Subtype.val : K₁ → K) t Subtype.val_injective
    have he : (fun a : Subtype.val '' t => (a.1 : K)) =
        (fun a : t => (a.1 : K)) ∘ e.symm := by
      funext a
      obtain ⟨b, rfl⟩ := e.surjective a
      simp [e]
    change AlgebraicIndependent k fun a : Subtype.val '' t => (a.1 : K)
    rw [he]
    exact h1.comp _ e.symm.injective
  obtain ⟨hIb, hinj, -⟩ := Matroid.comap_isBasis_iff.mp hI
  have hsub : Subtype.val '' t ⊆ var p '' S := by
    rintro _ ⟨a, ha, rfl⟩
    exact htG ha
  have hle := hind.encard_le_eRk_of_subset hsub
  rw [← hIb.encard_eq_eRk, hinj.encard_image, Subtype.val_injective.encard_image] at hle
  have : (Cardinal.mk t).toNat ≤ I.ncard :=
    ENat.toNat_le_toNat hle (Set.encard_ne_top_iff.mpr (Set.toFinite I))
  exact_mod_cast this

/-- Over an algebraically closed field the tensor product of two domains is a domain. -/
theorem isDomain_tensorProduct [IsAlgClosed k] (K₁ K₂ : Type) [CommRing K₁] [IsDomain K₁]
    [Algebra k K₁] [CommRing K₂] [IsDomain K₂] [Algebra k K₂] : IsDomain (K₁ ⊗[k] K₂) := by
  have := tensor_domain_over_algClosed k (FractionRing K₁) K₂
  let f : K₁ ⊗[k] K₂ →ₐ[k] FractionRing K₁ ⊗[k] K₂ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K₁ (FractionRing K₁)) (AlgHom.id k K₂)
  have hf : Function.Injective f :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K₂)
      (IsScalarTower.toAlgHom k K₁ (FractionRing K₁)).toLinearMap
      (IsFractionRing.injective K₁ (FractionRing K₁))
  exact hf.isDomain f.toRingHom

/-- A surjection from a tensor product of domains onto a domain of at least the dimension of the
tensor product is injective. -/
theorem injective_of_ringKrullDim_le [IsAlgClosed k] (K₁ K₂ : Type) [CommRing K₁] [IsDomain K₁]
    [Algebra k K₁] [CommRing K₂] [IsDomain K₂] [Algebra k K₂] [Algebra.FiniteType k K₁]
    [Algebra.FiniteType k K₂] {K : Type} [CommRing K] [Algebra k K] (μ : K₁ ⊗[k] K₂ →ₐ[k] K)
    (hμ : Function.Surjective μ) {a b n : ℕ} (h₁ : ringKrullDim K₁ ≤ a)
    (h₂ : ringKrullDim K₂ ≤ b) (h : ringKrullDim K = n) (hn : a + b ≤ n) :
    Function.Injective μ := by
  have := isDomain_tensorProduct (k := k) K₁ K₂
  refine (injective_iff_map_eq_zero μ).mpr fun c hc => ?_
  by_contra hc0
  have h3 := ringKrullDim_succ_le_of_surjective μ.toRingHom hμ
    (mem_nonZeroDivisors_of_ne_zero hc0) hc
  have : IsNoetherianRing K₁ := Algebra.FiniteType.isNoetherianRing k K₁
  rw [TauCeti.ringKrullDim_tensorProduct_of_isNoetherianRing_of_finiteType, h] at h3
  have h4 := h3.trans (add_le_add h₁ h₂)
  norm_cast at h4
  omega

/-- **Products.** If a transcendence basis `B` modulo `p` among the variables is compatible with
the partition of the variables into `S` and its complement, two points of the zero locus of `p`
can be glued along this partition. -/
theorem piecewise_mem_zeroLocus [IsAlgClosed k] {S : Set ι} {B : Finset ι}
    [DecidablePred (· ∈ S)]
    (hB : (varMatroid p).IsBase B) (h₁ : (varMatroid p).IsBasis (B ∩ S) S)
    (h₂ : (varMatroid p).IsBasis (B ∩ Sᶜ) Sᶜ) {x y : ι → k} (hx : x ∈ MvPolynomial.zeroLocus k p)
    (hy : y ∈ MvPolynomial.zeroLocus k p) : S.piecewise x y ∈ MvPolynomial.zeroLocus k p := by
  let K := MvPolynomial ι k ⧸ p
  let K₁ := Algebra.adjoin k (var p '' S)
  let K₂ := Algebra.adjoin k (var p '' Sᶜ)
  let μ : K₁ ⊗[k] K₂ →ₐ[k] K := Algebra.TensorProduct.productMap K₁.val K₂.val
  let θ : MvPolynomial ι k →ₐ[k] K₁ ⊗[k] K₂ := aeval fun i =>
    if h : i ∈ S then (⟨var p i, Algebra.subset_adjoin ⟨i, h, rfl⟩⟩ : K₁) ⊗ₜ[k] (1 : K₂)
    else (1 : K₁) ⊗ₜ[k] (⟨var p i, Algebra.subset_adjoin ⟨i, h, rfl⟩⟩ : K₂)
  have hμθ : μ.comp θ = Ideal.Quotient.mkₐ k p := by
    ext i
    by_cases h : i ∈ S <;> simp [μ, θ, h, var] <;> rfl
  have hμs : Function.Surjective μ := by
    have : Function.Surjective (μ.comp θ) := hμθ ▸ Ideal.Quotient.mkₐ_surjective k p
    exact Function.Surjective.of_comp this
  have hfin₁ : Algebra.FiniteType k K₁ :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.toFinite _, rfl⟩)
  have hfin₂ : Algebra.FiniteType k K₂ :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.toFinite _, rfl⟩)
  have hμi : Function.Injective μ := by
    refine injective_of_ringKrullDim_le K₁ K₂ μ hμs (ringKrullDim_adjoin_le p h₁)
      (ringKrullDim_adjoin_le p h₂) (ringKrullDim_quotient_eq_card p hB) (le_of_eq ?_)
    rw [← Set.sdiff_eq, Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ (Set.toFinite _),
      Set.ncard_coe_finset]
  have hev {z : ι → k} (hz : z ∈ MvPolynomial.zeroLocus k p) : ∀ f ∈ p, aeval z f = 0 := hz
  let χ : K₁ ⊗[k] K₂ →ₐ[k] k := Algebra.TensorProduct.productMap
    ((Ideal.Quotient.liftₐ p (aeval x) (hev hx)).comp K₁.val)
    ((Ideal.Quotient.liftₐ p (aeval y) (hev hy)).comp K₂.val)
  have hχ : χ.comp θ = aeval (S.piecewise x y) := by
    ext i
    by_cases h : i ∈ S <;> simp [χ, θ, h, var]
  intro f hf
  have h0 : θ f = 0 := hμi (by
    rw [map_zero]
    exact (AlgHom.congr_fun hμθ f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf))
  rw [← hχ, AlgHom.comp_apply, h0, map_zero]

end SectionConjecture.Phase2.ProductTheorem
