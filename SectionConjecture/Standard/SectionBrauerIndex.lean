import SectionConjecture.Standard.BrauerSpecialization
import SectionConjecture.Standard.CurveIndex
import SectionConjecture.Standard.SectionNeighbourhood

/-!
# Brauer classes on the decomposition pro-cover of a section

The injectivity in Proposition 24 of Pop and Stix, arXiv:1111.1354v1, §4.4.2, p. 16, for a class of
prime order `ℓ ≠ p` in the Brauer group of a finite extension `k` of `ℚ_p`, given by a central
division algebra `D` of degree `ℓ`.

* At a neighbourhood `X'` of the section `s`, `D` stays a domain over `k(X')`
  (`isDomain_tensor_neighbourhood`): otherwise `ℓ` divides the index of `X'`, which is a power
  of `p` as `s` lifts to `X'`.
* The function field of the decomposition pro-cover is the union of those of the neighbourhoods
  (`exists_neighbourhood_of_le`), and being a domain passes to the union
  (`isDomain_tensor_of_forall_finite`).
-/

open scoped TensorProduct

namespace SectionConjecture.Standard.SectionBrauerIndex

open IntermediateField

section Limit

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

/-- The map `D ⊗_k E → D ⊗_k E'` for intermediate fields `E ≤ E'`. -/
noncomputable def mapTensor (D : Type*) [Ring D] [Algebra k D] {E E' : IntermediateField F Ω}
    (h : E ≤ E') : D ⊗[k] E →ₐ[k] D ⊗[k] E' :=
  Algebra.TensorProduct.map (AlgHom.id k D) ((inclusion h).restrictScalars k)

theorem mapTensor_injective (D : Type*) [Ring D] [Algebra k D] {E E' : IntermediateField F Ω}
    (h : E ≤ E') : Function.Injective (mapTensor (k := k) D h) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := D)
    ((inclusion h).restrictScalars k).toLinearMap (inclusion_injective h)

theorem mapTensor_mapTensor (D : Type*) [Ring D] [Algebra k D] {E E' E'' : IntermediateField F Ω}
    (h : E ≤ E') (h' : E' ≤ E'') (x : D ⊗[k] E) :
    mapTensor (k := k) D h' (mapTensor D h x) = mapTensor D (h.trans h') x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul d e => rfl

/-- An element of `D ⊗_k M`, with `M` algebraic over `F`, comes from a finite extension of `F`
in `M`. -/
theorem exists_finite_mapTensor_eq [Algebra.IsAlgebraic F Ω] (D : Type*) [Ring D] [Algebra k D]
    (M : IntermediateField F Ω) (x : D ⊗[k] M) :
    ∃ (E : IntermediateField F Ω) (h : E ≤ M), FiniteDimensional F E ∧
      ∃ y, mapTensor (k := k) D h y = x := by
  induction x with
  | tmul d m =>
    exact ⟨F⟮(m : Ω)⟯, adjoin_simple_le_iff.mpr m.2,
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral,
      d ⊗ₜ ⟨m, mem_adjoin_simple_self F _⟩, rfl⟩
  | add x y hx hy =>
    obtain ⟨E, h, _, x', rfl⟩ := hx
    obtain ⟨E', h', _, y', rfl⟩ := hy
    refine ⟨E ⊔ E', sup_le h h', inferInstance,
      mapTensor D le_sup_left x' + mapTensor D le_sup_right y', ?_⟩
    rw [map_add, mapTensor_mapTensor, mapTensor_mapTensor]

/-- If every finite extension of `F` in `M` lies in an intermediate field `E'` such that
`D ⊗_k E'` is a domain, then `D ⊗_k M` is a domain. -/
theorem isDomain_tensor_of_forall_finite [Algebra.IsAlgebraic F Ω] (D : Type*) [Ring D]
    [Nontrivial D] [Algebra k D] (M : IntermediateField F Ω)
    (hM : ∀ E ≤ M, FiniteDimensional F E → ∃ E', E ≤ E' ∧ IsDomain (D ⊗[k] E')) :
    IsDomain (D ⊗[k] M) := by
  have : NoZeroDivisors (D ⊗[k] M) := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨E₁, h₁, _, x, rfl⟩ := exists_finite_mapTensor_eq D M x
    obtain ⟨E₂, h₂, _, y, rfl⟩ := exists_finite_mapTensor_eq D M y
    have hle : E₁ ⊔ E₂ ≤ M := sup_le h₁ h₂
    obtain ⟨E', hE', _⟩ := hM _ hle inferInstance
    have h0 : mapTensor (k := k) D (le_sup_left : E₁ ≤ E₁ ⊔ E₂) x *
        mapTensor D (le_sup_right : E₂ ≤ E₁ ⊔ E₂) y = 0 :=
      mapTensor_injective D hle (by
        rw [map_mul, mapTensor_mapTensor, mapTensor_mapTensor, hxy, map_zero])
    have h1 := congrArg (mapTensor (k := k) D hE') h0
    rw [map_mul, map_zero] at h1
    refine (mul_eq_zero.mp h1).imp (fun h => ?_) fun h => ?_
    all_goals
      rw [mapTensor_mapTensor] at h
      rw [mapTensor_injective D _ (h.trans (map_zero _).symm), map_zero]
  exact NoZeroDivisors.to_isDomain _

end Limit

section Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- A finite extension of `F` in the function field of the decomposition pro-cover of a section
`s` lies in the function field of a neighbourhood of `s`: the fixed field of the preimage of an
open subgroup of `π₁(X)` that contains the image of `s`. -/
theorem exists_neighbourhood_of_le [CharZero k] (s : GaloisSection k F)
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E]
    (hE : E ≤ fixedField ((s.toHom.toMonoidHom.range).comap
      (QuotientGroup.mk' (inertiaKernel k F)))) :
    ∃ H : OpenSubgroup (Pi1 k F), (∀ g, s.toHom g ∈ H) ∧
      E ≤ fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel k F))) := by
  have hfix : (s.toHom.toMonoidHom.range).comap (QuotientGroup.mk' (inertiaKernel k F)) ≤
      E.fixingSubgroup := (le_iff_le _ _).mp hE
  let H : OpenSubgroup (Pi1 k F) :=
    { toSubgroup := E.fixingSubgroup.map (QuotientGroup.mk' (inertiaKernel k F))
      isOpen' := QuotientGroup.isOpenMap_coe _ E.fixingSubgroup_isOpen }
  refine ⟨H, fun g => ?_, (le_iff_le _ _).mpr ?_⟩
  · obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
    exact ⟨σ, hfix ⟨g, hσ.symm⟩, hσ⟩
  · rintro σ ⟨τ, hτ, hτσ⟩
    have hn : τ⁻¹ * σ ∈ inertiaKernel k F := QuotientGroup.eq.mp hτσ
    have hm : τ⁻¹ * σ ∈ E.fixingSubgroup := hfix ⟨1, by
      rw [map_one]
      exact ((QuotientGroup.eq_one_iff _).mpr hn).symm⟩
    simpa using mul_mem hτ hm

/-- **A Brauer class of prime order `ℓ ≠ p` survives at the neighbourhoods of a section.** If `D`
were no domain over the function field `E` of the neighbourhood, `ℓ` would divide the degree of
every divisor. But the section lifts, so the index is a power of `p`. -/
theorem isDomain_tensor_neighbourhood (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F) (hg : 0 < genus k F)
    (s : GaloisSection k F) (H : OpenSubgroup (Pi1 k F)) (hs : ∀ g, s.toHom g ∈ H)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (D : Type*) [DivisionRing D] [Algebra k D]
    [FiniteDimensional k D] (hD : Module.finrank k D = ℓ ^ 2) :
    IsDomain (D ⊗[k] fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel k F)))) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨hE, ⟨t⟩⟩ := exists_section_of_openSubgroup hF s H hs
  have := finiteDimensional_fixedField_open_preimage H
  by_contra h
  obtain ⟨n, ⟨A, hA⟩, -⟩ := exists_index_eq_prime_pow_of_section p k _ hE
    (hg.trans_le (genus_le_genus hF hE)) t
  have hdvd := BrauerSpecialization.dvd_deg_of_not_isDomain_tensor hE D hℓ hD h A
  rw [hA] at hdvd
  exact hℓp ((Nat.prime_dvd_prime_iff_eq hℓ Fact.out).mp
    (hℓ.dvd_of_dvd_pow (by exact_mod_cast hdvd)))

end Curve

end SectionConjecture.Standard.SectionBrauerIndex
