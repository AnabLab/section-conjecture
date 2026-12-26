/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.PrimesOver
import all TauCeti.RingTheory.Ideal.PrimesOver
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import SectionConjecture.Ported.TauCeti.NumberField.LocalGlobal.Semilocal.GaloisAction
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Equivariant reindexing of primes above a set

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/RingTheory/Ideal/PrimesOver.lean`,
`TauCeti/NumberTheory/RamificationInertia/Galois.lean`.
The equivalence and Galois action are the parts missing from the pinned version
and the earlier action on a single fibre.
The `import all` exposes `HeightOneSpectrum.liesOverEquivPrimesOver` so that the
forward and inverse maps preserve the underlying ideal by definition.
-/

public section

namespace TauCeti

open IsDedekindDomain

variable (R B : Type*) [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
  [Algebra R B] [Algebra.IsIntegral R B] [FaithfulSMul R B]

/-- Primes above a set correspond to the sigma family of primes over each member of that set.
The forward map keeps the top prime; the inverse indexes it by its contraction. -/
def sigmaPrimesOverEquivPrimesAbove (S : Set (HeightOneSpectrum R)) :
    (Σ v : S, v.1.asIdeal.primesOver B) ≃ ↥(HeightOneSpectrum.primesAbove R B S) :=
  (Equiv.sigmaCongrRight fun v : S ↦
    (HeightOneSpectrum.liesOverEquivPrimesOver B v.1).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun h ↦ HeightOneSpectrum.asIdeal_injective h.over.symm,
          fun h ↦ ⟨congrArg HeightOneSpectrum.asIdeal h.symm⟩⟩)).trans
    (Equiv.sigmaSubtypeFiberEquivSubtype (HeightOneSpectrum.under R)
      (fun w ↦ HeightOneSpectrum.mem_primesAbove_iff R B S w))

/-- The sigma-to-primes-above equivalence preserves the underlying top ideal. -/
@[simp]
theorem sigmaPrimesOverEquivPrimesAbove_apply_asIdeal (S : Set (HeightOneSpectrum R))
    (p : Σ v : S, v.1.asIdeal.primesOver B) :
    (sigmaPrimesOverEquivPrimesAbove R B S p).1.asIdeal = p.2.1 :=
  (rfl)

/-- The inverse indexes a prime above the set by its contraction. -/
@[simp]
theorem sigmaPrimesOverEquivPrimesAbove_symm_apply_fst (S : Set (HeightOneSpectrum R))
    (w : ↥(HeightOneSpectrum.primesAbove R B S)) :
    ((sigmaPrimesOverEquivPrimesAbove R B S).symm w).1.1 = w.1.under R :=
  (rfl)

/-- The inverse preserves the underlying top ideal. -/
@[simp]
theorem sigmaPrimesOverEquivPrimesAbove_symm_apply_snd (S : Set (HeightOneSpectrum R))
    (w : ↥(HeightOneSpectrum.primesAbove R B S)) :
    ((sigmaPrimesOverEquivPrimesAbove R B S).symm w).2.1 = w.1.asIdeal :=
  (rfl)

end TauCeti

namespace TauCeti

open NumberField
open scoped NumberField Pointwise

section PrimesOver

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

/-- A prime above a base ideal has the same stabilizer as its underlying ideal. -/
@[simp]
theorem stabilizer_primesOver_ringOfIntegers {p : Ideal (𝓞 K)} (P : p.primesOver (𝓞 L)) :
    MulAction.stabilizer (L ≃ₐ[K] L) P =
      MulAction.stabilizer (L ≃ₐ[K] L) (P : Ideal (𝓞 L)) := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, ← Subtype.val_inj,
    coe_smul_primesOver_ringOfIntegers]

/-- The Galois group acts transitively on primes above any fixed base ideal. -/
instance isPretransitive_primesOver_ringOfIntegers [IsGalois K L] {p : Ideal (𝓞 K)} :
    MulAction.IsPretransitive (L ≃ₐ[K] L) (p.primesOver (𝓞 L)) where
  exists_smul_eq P Q := by
    obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p P.1 Q.1 (L ≃ₐ[K] L)
    exact ⟨σ, Subtype.ext ((coe_smul_primesOver_ringOfIntegers K L σ P).trans hσ)⟩

/-- The automorphism action on primes above a set, transported from the primes-over fibres. -/
noncomputable instance primesAboveRingOfIntegersMulAction
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    MulAction (L ≃ₐ[K] L)
      ↥(IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S) :=
  (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm.mulAction (L ≃ₐ[K] L)

/-- The canonical primes-above carrier and its fibre reindexing are equivariantly equivalent. -/
@[simp]
theorem sigmaPrimesOverEquivPrimesAbove_smul
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (p : Σ v : S, v.1.asIdeal.primesOver (𝓞 L)) :
    sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S (σ • p) =
      σ • sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S p := by
  -- The transported action applies the inverse reindexing, the fibre action, then reindexing.
  change _ = sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S
    (σ • (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).symm
      (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S p))
  rw [Equiv.symm_apply_apply]

/-- On underlying ideals, the primes-above action is the canonical pointwise ideal action. -/
@[simp]
theorem asIdeal_smul_primesAbove_ringOfIntegers
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (σ : L ≃ₐ[K] L)
    (w : ↥(IsDedekindDomain.HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S)) :
    (σ • w).1.asIdeal = σ • w.1.asIdeal := by
  obtain ⟨p, rfl⟩ := (sigmaPrimesOverEquivPrimesAbove (𝓞 K) (𝓞 L) S).surjective w
  rw [← sigmaPrimesOverEquivPrimesAbove_smul]
  rcases p with ⟨v, P⟩
  simp only [sigmaPrimesOverEquivPrimesAbove_apply_asIdeal, Sigma.smul_mk,
    coe_smul_primesOver_ringOfIntegers]

end PrimesOver

end TauCeti
