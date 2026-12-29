/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.NumberField.Global.Ideles.ClassGroup
import all SectionConjecture.Ported.TauCeti.NumberField.Global.Ideles.GaloisAction

/-!
# The principal S-idèles and the action on S-units

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/NumberTheory/NumberField/Global/Ideles/Basic.lean`,
`TauCeti/NumberTheory/NumberField/Global/Ideles/GaloisAction.lean`.
Includes the embedding of the infinite idèles and the remaining results on S-idèles.
The class group criterion and the Galois action on idèles were split into earlier modules.
The finite projection is evaluated with the pinned coercion lemmas.
The `import all` unfolds `sIdeles` to apply the earlier valuation criteria directly
to principal idèles.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace

namespace NumberField.IdeleGroup

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The idele with the given infinite component and all finite components equal to `1`. -/
def ofInfiniteIdele : (InfiniteAdeleRing K)ˣ →* IdeleGroup R K :=
  Units.map (MonoidHom.inl (InfiniteAdeleRing K) (FiniteAdeleRing R K))

@[simp]
theorem coe_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    (ofInfiniteIdele R K a : AdeleRing R K) =
      ((a : InfiniteAdeleRing K), (1 : FiniteAdeleRing R K)) :=
  (rfl)

/-- The finite component of `ofInfiniteIdele R K a` is trivial. -/
@[simp]
theorem toFiniteIdele_ofInfiniteIdele (a : (InfiniteAdeleRing K)ˣ) :
    toFiniteIdele R K (ofInfiniteIdele R K a) = 1 :=
  Units.ext (by rw [coe_toFiniteIdele, coe_ofInfiniteIdele, Units.val_one])

end NumberField.IdeleGroup

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped AdeleGaloisAction Pointwise TensorProduct

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [NumberField L] [Algebra K L]

variable {K L} {S : Set (HeightOneSpectrum (𝓞 K))}

variable (S) in
/-- An idele whose finite components are all `1` is an `S`-idele. -/
theorem ofInfiniteIdele_mem_sIdeles (x : (InfiniteAdeleRing L)ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 L) L x ∈ sIdeles L S :=
  mem_sIdeles_iff.2 fun w _ ↦ by
    rw [coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
    exact map_one _

variable (S) in
/-- A principal idele is an `S`-idele exactly when it comes from an `S`-unit of `L`, a unit at
every finite place of `L` not above `S`. -/
theorem unitEmbedding_mem_sIdeles_iff (a : Lˣ) :
    IdeleGroup.unitEmbedding (𝓞 L) L a ∈ sIdeles L S ↔
      a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L :=
  IdeleGroup.forall_valued_ideleFiniteCoord_unitEmbedding_eq_one_iff a

/-- **The principal `S`-ideles are those of the `S`-units**: `Lˣ ∩ I_{L,S} = U_{L,S}`. This is
`NumberField.IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit` read on `sIdeles L S`. -/
theorem mem_principalSubgroup_iff_exists_mem_unit_of_mem_sIdeles {x : IdeleGroup (𝓞 L) L}
    (hx : x ∈ sIdeles L S) :
    x ∈ IdeleGroup.principalSubgroup (𝓞 L) L ↔
      ∃ a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L,
        IdeleGroup.unitEmbedding (𝓞 L) L a = x :=
  IdeleGroup.mem_principalSubgroup_iff_exists_mem_unit hx

/-- **Every idele class is the class of an `S`-idele**, when the classes of the primes of `L`
above `S` generate the ideal class group of `L`: `I_L = Lˣ · I_{L,S}`. This is
`NumberField.IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq` read on
`sIdeles L S`. -/
theorem exists_mem_sIdeles_mk_eq
    (hS : Subgroup.closure (HeightOneSpectrum.classGroupMk ''
      (primesAbove (𝓞 K) (𝓞 L) S)) = ⊤) (c : IdeleClassGroup (𝓞 L) L) :
    ∃ x ∈ sIdeles L S, (x : IdeleClassGroup (𝓞 L) L) = c :=
  IdeleClassGroup.exists_valued_ideleFiniteCoord_eq_one_and_mk_eq hS c

variable [NumberField K]

/-- **The `S`-units are stable under the Galois action**: they are the units whose principal
ideles are `S`-ideles. -/
theorem smul_mem_unit_primesAbove (σ : L ≃ₐ[K] L) {a : Lˣ}
    (ha : a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L) :
    σ • a ∈ (primesAbove (𝓞 K) (𝓞 L) S).unit L := by
  rw [← unitEmbedding_mem_sIdeles_iff, ← smul_unitEmbedding]
  exact smul_mem_sIdeles σ ((unitEmbedding_mem_sIdeles_iff S a).2 ha)

variable (L S) in
/-- The Galois action of `Aut(L/K)` on the `S`-units of `L`, restricted from the action on
`Lˣ`. -/
instance unitPrimesAboveMulDistribMulAction :
    MulDistribMulAction (L ≃ₐ[K] L) ((primesAbove (𝓞 K) (𝓞 L) S).unit L) :=
  letI : SMul (L ≃ₐ[K] L) ((primesAbove (𝓞 K) (𝓞 L) S).unit L) :=
    ⟨fun σ a ↦ ⟨σ • a.1, smul_mem_unit_primesAbove σ a.2⟩⟩
  Subtype.coe_injective.mulDistribMulAction (Subgroup.subtype _) fun _ _ ↦ rfl

/-- The Galois action on an `S`-unit is the Galois action on the underlying unit. -/
@[simp]
theorem coe_smul_unit_primesAbove (σ : L ≃ₐ[K] L) (a : (primesAbove (𝓞 K) (𝓞 L) S).unit L) :
    ((σ • a : (primesAbove (𝓞 K) (𝓞 L) S).unit L) : Lˣ) = σ • (a : Lˣ) :=
  (rfl)

end TauCeti.GlobalNumberFields
