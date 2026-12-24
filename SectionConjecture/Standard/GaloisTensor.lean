import SectionConjecture.Standard.GaloisDescentHom
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Separation by field automorphisms

For the descent in §4 (splitlocal.tex, l.72–74), the algebraically closed overfield may
contain transcendental elements. First compute the common fixed field by extending
automorphisms from a transcendence basis. Then a minimal relation argument shows that
the graphs of automorphisms detect every nonzero element of the tensor square.

Compare `OAI/LinearAlgebra/Descent/Rational.lean` for extension of a field automorphism
and descent of invariant subspaces. Here we allow an automorphism of the polynomial ring
that also moves variables and work directly with the conjugates of a finite independent
family to prove injectivity.
-/

namespace SectionConjecture.Standard

open scoped TensorProduct
open Module

section FixedField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]

private theorem extend_polynomial_equiv
    {R : Type} [CommRing R] [Algebra K R] [Algebra R L] [IsScalarTower K R L]
    {I : Type} (x : I → L) (hx : IsTranscendenceBasis R x)
    (e : MvPolynomial I R ≃+* MvPolynomial I R)
    (he : ∀ a : K, e (MvPolynomial.C (algebraMap K R a)) = MvPolynomial.C (algebraMap K R a)) :
    ∃ σ : L ≃ₐ[K] L, ∀ P : MvPolynomial I R, σ (MvPolynomial.aeval x P) =
      MvPolynomial.aeval x (e P) := by
  let S := Algebra.adjoin R (Set.range x)
  let : IsAlgClosure S L := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx
  let f : MvPolynomial I R ≃ₐ[R] S := hx.1.aevalEquiv
  let g : S ≃+* S := f.symm.toRingEquiv.trans (e.trans f.toRingEquiv)
  let s : L ≃+* L := IsAlgClosure.equivOfEquiv L L g
  have hs (P : MvPolynomial I R) : s (MvPolynomial.aeval x P) =
      MvPolynomial.aeval x (e P) := by
    have hf (Q : MvPolynomial I R) : algebraMap S L (f Q) = MvPolynomial.aeval x Q :=
      hx.1.algebraMap_aevalEquiv Q
    rw [← hf P, IsAlgClosure.equivOfEquiv_algebraMap L L g, ← hf (e P)]
    simp [g]
  refine ⟨{ s with commutes' := fun a => ?_ }, hs⟩
  simpa [IsScalarTower.algebraMap_apply K R L, he a] using
    hs (MvPolynomial.C (algebraMap K R a))

private theorem exists_equiv_send_transcendental {z : L} (hz : Transcendental K z) :
    ∃ σ : L ≃ₐ[K] L, σ z = z + 1 := by
  classical
  have hsingle : AlgebraicIndepOn K id ({z} : Set L) :=
    (algebraicIndependent_singleton_iff (R := K) (x := fun i : ({z} : Set L) => (i : L))
      ⟨z, rfl⟩).mpr hz
  obtain ⟨B, hB, hbas⟩ := exists_isTranscendenceBasis_superset hsingle
  let j : B := ⟨z, hB (Set.mem_singleton z)⟩
  let a : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + if i = j then 1 else 0)
  let b : MvPolynomial B K →ₐ[K] MvPolynomial B K :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - if i = j then 1 else 0)
  let e : MvPolynomial B K ≃ₐ[K] MvPolynomial B K := AlgEquiv.ofAlgHom a b
    (by ext i; by_cases h : i = j <;> simp [a, b, h])
    (by ext i; by_cases h : i = j <;> simp [a, b, h])
  obtain ⟨σ, hσ⟩ := extend_polynomial_equiv (K := K) Subtype.val hbas
    e.toRingEquiv (fun c => e.commutes c)
  refine ⟨σ, ?_⟩
  simpa [e, a, j] using hσ (MvPolynomial.X j)

/-- In an algebraically closed extension of a characteristic-zero field, an element fixed by
all automorphisms over the base belongs to the base field. -/
theorem mem_base_of_fixed_algEquiv [CharZero K] (z : L)
    (hz : ∀ σ : L ≃ₐ[K] L, σ z = z) : ∃ c : K, algebraMap K L c = z := by
  by_cases ha : IsAlgebraic K z
  · let A := algebraicClosure K L
    let x : A := ⟨z, mem_algebraicClosure_iff.mpr ha⟩
    let : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    let : IsGalois K A := { to_isSeparable := inferInstance, to_normal := inferInstance }
    have hfixed (τ : A ≃ₐ[K] A) : τ x = x := by
      obtain ⟨I, v, hv⟩ := exists_isTranscendenceBasis' A L
      let e := MvPolynomial.mapEquiv I τ.toRingEquiv
      obtain ⟨σ, hσ⟩ := extend_polynomial_equiv (K := K) v hv e
        (fun c => by simp [e, MvPolynomial.mapEquiv_apply, τ.commutes c])
      apply Subtype.ext
      simpa [e, MvPolynomial.mapEquiv_apply, x, hz σ] using
        (hσ (MvPolynomial.C x)).symm
    obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfixed
    exact ⟨c, congrArg Subtype.val hc⟩
  · obtain ⟨σ, hσ⟩ := exists_equiv_send_transcendental ha
    rw [hz σ] at hσ
    exact (one_ne_zero (add_right_injective z (hσ.symm.trans (add_zero z).symm))).elim

end FixedField

private theorem galois_orbit_relation_eq_zero
    {K L : Type} [Field K] [Field L] [Algebra K L]
    (hfix : ∀ a : L, (∀ σ : L ≃ₐ[K] L, σ a = a) → ∃ b : K, algebraMap K L b = a)
    {I : Type} [Fintype I] (x : I → L) (hx : LinearIndependent K x)
    (c : I → L) (hc : ∀ σ : L ≃ₐ[K] L, ∑ i, c i * σ (x i) = 0) : c = 0 := by
  classical
  by_contra hne
  let supp (u : I → L) := Finset.univ.filter fun i => u i ≠ 0
  let rel (u : I → L) := ∀ σ : L ≃ₐ[K] L, ∑ i, u i * σ (x i) = 0
  -- Normalize a shortest nonzero relation at one coefficient.
  let P (n : ℕ) := ∃ u : I → L, rel u ∧ u ≠ 0 ∧ (supp u).card = n
  have hex : ∃ n, P n := ⟨(supp c).card, c, hc, hne, rfl⟩
  obtain ⟨v, hv, hvne, hmin⟩ := Nat.find_spec hex
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hvne (funext h)
  let u (i : I) := (v j)⁻¹ * v i
  have huj : u j = 1 := inv_mul_cancel₀ hj
  have huS : supp u = supp v := by
    ext i
    simp [supp, u, hj]
  have hu : rel u := by
    intro σ
    change ∑ i, ((v j)⁻¹ * v i) * σ (x i) = 0
    simp only [mul_assoc, ← Finset.mul_sum, hv σ, mul_zero]
  have hfixed (τ : L ≃ₐ[K] L) (i : I) : τ (u i) = u i := by
    let d (i : I) := τ (u i) - u i
    have huτ (σ : L ≃ₐ[K] L) : ∑ i, τ (u i) * σ (x i) = 0 := by
      simpa only [map_sum, map_mul, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, map_zero]
        using congrArg τ (hu (σ.trans τ.symm))
    have hd : rel d := by
      intro σ
      simp only [d, sub_mul, Finset.sum_sub_distrib, huτ σ, hu σ, sub_zero]
    have hsub : supp d ⊆ supp u := by
      intro k hk
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      intro h
      exact hk (by simp [d, h])
    -- Galois conjugation preserves the relation, and the difference loses the pivot.
    have hstrict : supp d ⊂ supp u := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro h
      have hj' : j ∈ supp d := h ▸ (by simp [supp, huj] : j ∈ supp u)
      simp [supp, d, huj] at hj'
    have hdz : d = 0 := by
      by_contra hdne
      have hle := Nat.find_min' hex (show P (supp d).card from ⟨d, hd, hdne, rfl⟩)
      have hlt := Finset.card_lt_card hstrict
      rw [huS, hmin] at hlt
      exact (not_lt_of_ge hle) hlt
    exact sub_eq_zero.mp (congrFun hdz i)
  choose a ha using fun i => hfix (u i) (fun τ => hfixed τ i)
  have heq : ∑ i, a i • x i = 0 := by
    simp only [Algebra.smul_def]
    have h := hu (AlgEquiv.refl : L ≃ₐ[K] L)
    change ∑ i, u i * x i = 0 at h
    simpa only [ha] using h
  have haz : a j = 0 := Fintype.linearIndependent_iff.mp hx a heq j
  have hone : (1 : L) = 0 := by simpa [haz, huj] using (ha j).symm
  exact one_ne_zero hone

/-- The Galois tensor map is injective when the common fixed field is the base field. -/
private theorem galoisTensorHom_injective_of_fixed (K L : Type) [Field K] [Field L] [Algebra K L]
    (hfix : ∀ a : L, (∀ σ : L ≃ₐ[K] L, σ a = a) → ∃ b : K, algebraMap K L b = a) :
    Function.Injective (galoisTensorHom K L) := by
  classical
  change Function.Injective (galoisTensorHom K L).toLinearMap
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro t ht
  let b := Basis.ofVectorSpace K L
  let r := (b.baseChange L).repr t
  have hre : (∑ i : r.support, r i • (1 ⊗ₜ[K] b i : L ⊗[K] L)) = t := by
    rw [Finset.sum_coe_sort r.support (fun i => r i • (1 ⊗ₜ[K] b i : L ⊗[K] L))]
    simpa only [← Basis.baseChange_apply, Finsupp.linearCombination_apply, Finsupp.sum]
      using (b.baseChange L).linearCombination_repr t
  have hr (σ : L ≃ₐ[K] L) : ∑ i : r.support, r i * σ (b i) = 0 := by
    rw [← hre, map_sum] at ht
    simpa [galoisTensorHom_tmul, Finset.sum_apply] using congrFun ht σ
  have hz := galois_orbit_relation_eq_zero hfix (fun i : r.support => b i)
    (b.linearIndependent.comp (fun i : r.support => i.val) Subtype.val_injective)
    (fun i => r i) hr
  rw [← hre]
  apply Finset.sum_eq_zero
  intro i _
  rw [congrFun hz i]
  exact zero_smul _ _

/-- For an algebraically closed extension of a characteristic-zero field, the maps
`x ⊗ y ↦ x σ(y)` jointly detect all tensors. -/
theorem galoisTensorHom_injective (K L : Type) [Field K] [Field L] [Algebra K L]
    [CharZero K] [IsAlgClosed L] : Function.Injective (galoisTensorHom K L) :=
  galoisTensorHom_injective_of_fixed K L mem_base_of_fixed_algEquiv

end SectionConjecture.Standard
