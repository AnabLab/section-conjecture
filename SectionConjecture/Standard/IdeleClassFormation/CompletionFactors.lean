import SectionConjecture.Standard.IdeleClassFormation.FiniteProjection
import TauCeti.RingTheory.Semisimple.BlockCount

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

/-- TauCeti's factor isomorphisms evaluate the corresponding coordinate of
an arbitrary element. Multiply by the idempotent supported on that factor. -/
theorem exists_equiv_factors [Finite I] [Finite J] (e : (∀ i, L i) ≃+* (∀ j, M j)) :
    ∃ σ : I ≃ J, ∀ i, ∃ f : L i ≃+* M (σ i), ∀ x, f (x i) = e x (σ i) := by
  classical
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_factors_of_ringEquiv_pi e
  refine ⟨σ, fun i ↦ ?_⟩
  obtain ⟨f, hf⟩ := hσ i
  refine ⟨f, fun x ↦ ?_⟩
  have h := congrFun (congrArg e (Pi.single_mul_left (f := x) (i := i) 1)) (σ i)
  simpa only [map_mul, hf, Pi.single_eq_same, Pi.mul_apply, map_one, one_mul] using h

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
