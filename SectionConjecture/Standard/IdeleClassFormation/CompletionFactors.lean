import SectionConjecture.Standard.IdeleClassFormation.FiniteProjection

/-!
# Matching factors of two products of fields

A ring equivalence between two finite products of fields matches their factors
bijectively. We need the matching together with the equation on every element
of the product to compare two presentations of the completions over a prime.
-/

noncomputable section

namespace SectionConjecture.Standard

section

variable {I J : Type} {L : I → Type} {M : J → Type}
  [∀ i, Field (L i)] [∀ j, Field (M j)]

private theorem exists_factor [Finite I] (e : (∀ i, L i) ≃+* (∀ j, M j)) (j : J) :
    ∃ i, ∀ x y : ∀ i, L i, x i = y i → e x j = e y j := by
  classical
  let := Fintype.ofFinite I
  have h : ∃ i, e (Pi.single i 1) j ≠ 0 := by
    by_contra! he
    have h₁ := congrFun (map_one e) j
    rw [← Finset.univ_sum_single (1 : ∀ i, L i), map_sum, Finset.sum_apply] at h₁
    simp [he] at h₁
  obtain ⟨i, hi⟩ := h
  refine ⟨i, fun x y hxy ↦ mul_left_cancel₀ hi ?_⟩
  have hmul : Pi.single i (1 : L i) * x = Pi.single i 1 * y := by
    rw [← Pi.single_mul_left, ← Pi.single_mul_left, hxy]
  simpa only [map_mul, Pi.mul_apply] using congrFun (congrArg e hmul) j

private theorem index_eq {i j : I}
    (h : ∀ x y : ∀ i, L i, x i = y i → x j = y j) : i = j := by
  classical
  by_contra hij
  have := h (Pi.single j 1) 0 (by simp [hij])
  simp at this

/-- A ring equivalence between finite products of fields is a permutation
of factors followed by a ring equivalence in each factor. -/
theorem exists_equiv_factors [Finite I] [Finite J] (e : (∀ i, L i) ≃+* (∀ j, M j)) :
    ∃ σ : I ≃ J, ∀ i, ∃ f : L i ≃+* M (σ i), ∀ x, f (x i) = e x (σ i) := by
  classical
  choose g hg using exists_factor e
  choose f hf using exists_factor e.symm
  have hgf : Function.LeftInverse g f := by
    intro i
    apply index_eq (L := L)
    intro x y h
    simpa only [RingEquiv.symm_apply_apply] using hf i _ _ (hg (f i) x y h)
  have hfg : Function.LeftInverse f g := by
    intro j
    apply index_eq (L := M)
    intro x y h
    simpa only [RingEquiv.apply_symm_apply] using hg j _ _ (hf (g j) x y h)
  refine ⟨⟨f, g, hgf, hfg⟩, fun i ↦ ?_⟩
  let a := fun x : L i ↦ e (Pi.single i x) (f i)
  have ha (x : ∀ i, L i) : a (x i) = e x (f i) :=
    hg (f i) (Pi.single i (x i)) x (by rw [hgf i, Pi.single_eq_same])
  let b := fun y : M (f i) ↦ e.symm (Pi.single (f i) y) i
  have hb (y : ∀ j, M j) : b (y (f i)) = e.symm y i := hf _ _ _ (Pi.single_eq_same _ _)
  refine ⟨{ toFun := a, invFun := b, left_inv := ?_, right_inv := ?_,
            map_mul' := ?_, map_add' := ?_ }, ha⟩
  · intro x
    change b (e (Pi.single i x) (f i)) = x
    rw [hb, RingEquiv.symm_apply_apply, Pi.single_eq_same]
  · intro y
    change a (e.symm (Pi.single (f i) y) i) = y
    rw [ha, RingEquiv.apply_symm_apply, Pi.single_eq_same]
  · intro x y
    simp only [a, Pi.single_mul, map_mul, Pi.mul_apply]
  · intro x y
    simp only [a, Pi.single_add, map_add, Pi.add_apply]

end

open NumberField IsDedekindDomain HeightOneSpectrum Semilocal
open scoped TensorProduct AdicCompletionExtension

variable (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- The finite places of K over p. -/
abbrev placesOverPrime :=
  {v : HeightOneSpectrum (𝓞 K) // v.asIdeal.LiesOver (padicPrime p).asIdeal}

/-- Each field factor in a decomposition of ℚ_p ⊗ K is one completion of K.
The equivalences remember both K and the specified ℚ_p-action. -/
theorem exists_completion_factors (I : Type) [Finite I] (L : I → Type)
    [∀ i, Field (L i)] [∀ i, CharZero (L i)] [∀ i, Algebra K (L i)]
    [∀ i, Algebra ℚ_[p] (L i)]
    (hL : Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (L i)).toRatAlgHom
        (algebraMap K (L i)).toRatAlgHom)) :
    ∃ σ : I ≃ placesOverPrime K p, ∀ i, ∃ f : L i ≃ₐ[K] (σ i).val.adicCompletion K,
      ∀ a : ℚ_[p], f (algebraMap ℚ_[p] (L i) a) = padicToCompletion p K (σ i) a := by
  let e := AlgEquiv.ofBijective _ hL
  let t := (Algebra.TensorProduct.comm ℚ ℚ_[p] K).toRingEquiv.trans
    (padicSemilocalEquiv p K).toRingEquiv
  obtain ⟨σ, hσ⟩ := exists_equiv_factors (e.symm.toRingEquiv.trans t)
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := hσ i
  have h (a : ℚ_[p]) (x : K) :
      f (algebraMap ℚ_[p] (L i) a * algebraMap K (L i) x) =
        algebraMap K ((σ i).val.adicCompletion K) x * padicToCompletion p K (σ i) a := by
    have h' := hf (e (a ⊗ₜ[ℚ] x))
    change f (e (a ⊗ₜ[ℚ] x) i) = t (e.symm (e (a ⊗ₜ[ℚ] x))) (σ i) at h'
    rw [e.symm_apply_apply] at h'
    exact h'.trans (padicSemilocalEquiv_tmul p K x a (σ i))
  have hK (x : K) :
      f (algebraMap K (L i) x) = algebraMap K ((σ i).val.adicCompletion K) x := by
    simpa only [map_one, one_mul, mul_one] using h 1 x
  refine ⟨AlgEquiv.ofRingEquiv hK, fun a ↦ ?_⟩
  simpa only [map_one, one_mul, mul_one, AlgEquiv.ofRingEquiv_apply] using h a 1

attribute [local instance] fact_prime_of_mem_filter_prime

variable (S : Finset ℕ) (I : S.filter Nat.Prime → Type)
  (σ : ∀ p : S.filter Nat.Prime, I p ≃ placesOverPrime K p)

/-- Recover a place over S from its rational prime and its field factor. -/
def factorPlace : (Σ p, I p) ↪ HeightOneSpectrum (𝓞 K) where
  toFun x := (σ x.1 x.2).val
  inj' := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    change (σ p i).val = (σ q j).val at h
    have h' := congrArg (fun w : HeightOneSpectrum (𝓞 K) ↦ w.under (𝓞 ℚ)) h
    rw [under_eq_of_liesOver (σ p i).property, under_eq_of_liesOver (σ q j).property] at h'
    have hpq : p = q := Subtype.ext (congrArg (fun z : Nat.Primes ↦ z.val)
      (Rat.HeightOneSpectrum.primesEquiv.symm.injective h'))
    subst q
    exact congrArg (Sigma.mk p) ((σ p).injective (Subtype.ext h))

/-- These factors account for precisely the places above S. -/
theorem range_factorPlace : Set.range (factorPlace K S I σ) = placesAboveS K S := by
  ext v
  rw [← primesAbove_placesAboveS ℚ S K, mem_primesAbove_iff, placesAboveS_rat]
  constructor
  · rintro ⟨⟨p, i⟩, rfl⟩
    exact ⟨p, (under_eq_of_liesOver (σ p i).property).symm⟩
  · rintro ⟨p, hp⟩
    change padicPrime p = v.under (𝓞 ℚ) at hp
    have hv : v.asIdeal.LiesOver (padicPrime p).asIdeal := by rw [hp]; infer_instance
    exact ⟨⟨p, (σ p).symm ⟨v, hv⟩⟩, congrArg Subtype.val ((σ p).apply_symm_apply ⟨v, hv⟩)⟩

/-- A finite sum over the places above S can be grouped according to the
specified factorizations at each prime. -/
theorem sum_factorPlace [∀ p, Fintype (I p)] {A : Type} [AddCommMonoid A]
    (f : HeightOneSpectrum (𝓞 K) → A) :
    ∑ v ∈ Finset.univ.map (factorPlace K S I σ), f v =
      ∑ p, ∑ i, f (σ p i).val := by
  rw [Finset.sum_map, Fintype.sum_sigma]
  rfl

end SectionConjecture.Standard
