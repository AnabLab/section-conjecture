import SectionConjecture.Standard.IdeleClassDivisibility.TwoPlaces

/-!
# Principal primes split completely in the Hilbert class field

Let `H` be the Hilbert class field of a number field `F`. Its degree is the class number of `F`
(`finrank_hilbertClassField`), and an element of `Gal(H/F)` that stabilizes a place of `H` above a
principal prime of `F` is trivial (`eq_one_of_mem_stabilizer_of_principal`).
-/

noncomputable section

namespace SectionConjecture.Standard

open IsDedekindDomain HeightOneSpectrum NumberField TauCeti
  TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

open scoped Pointwise

variable (F : Type) [Field F] [NumberField F]

/-- The degree of the Hilbert class field is the class number. -/
theorem finrank_hilbertClassField :
    Module.finrank F (hilbertClassField F) = NumberField.classNumber F := by
  rw [← card_ideleClassNormQuotient, range_ideleClassNormMap_rayClassField,
    ← ker_rayClassQuotient, ← Subgroup.index_eq_card, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (rayClassQuotient_surjective _), Subgroup.card_top,
    Nat.card_congr (oneEquivClassGroup (K := F)).toEquiv,
    Nat.card_eq_fintype_card]
  rfl

variable {F}

/-- If `v = (π)` is principal, every value of the valuation at `v` is taken by an element of `F`
that is a unit at all other finite places. -/
theorem exists_valuation_eq_of_principal {v : HeightOneSpectrum (𝓞 F)} {π : 𝓞 F}
    (hπ : v.asIdeal = Ideal.span {π}) (x : (v.adicCompletion F)ˣ) :
    ∃ c : Fˣ, v.valuation F (c : F) = Valued.v (x : v.adicCompletion F) ∧
      ∀ w ≠ v, w.valuation F (c : F) = 1 := by
  have hπ0 : π ≠ 0 := by
    rintro rfl
    exact v.ne_bot (hπ.trans (by simp))
  have hπF : (π : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hπ0
  obtain ⟨m, hm⟩ : ∃ m : ℤ, WithZero.exp m = Valued.v (x : v.adicCompletion F) :=
    ⟨_, WithZero.exp_log ((Valuation.ne_zero_iff _).2 x.ne_zero)⟩
  refine ⟨Units.mk0 (π : F) hπF ^ (-m), ?_, fun w hw ↦ ?_⟩
  · have h1 : v.valuation F (π : F) = WithZero.exp (-1 : ℤ) :=
      (v.valuation_of_algebraMap π).trans (v.intValuation_singleton hπ0 hπ)
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, h1, ← hm, ← WithZero.exp_zsmul]
    simp
  · have h1 : w.valuation F (π : F) = 1 := by
      refine (w.valuation_eq_one_iff_notMem (K := F)).2 fun h ↦ hw ?_
      have h2 : v.asIdeal ≤ w.asIdeal := by
        rw [hπ, Ideal.span_singleton_le_iff_mem]
        exact h
      exact (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2)).symm
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, h1, one_zpow]

/-- The local Artin symbols of the Hilbert class field at a principal prime are trivial. -/
theorem localArtinAt_hilbertClassField_eq_one {v : HeightOneSpectrum (𝓞 F)} {π : 𝓞 F}
    (hπ : v.asIdeal = Ideal.span {π}) (x : (v.adicCompletion F)ˣ) :
    localArtinAt F (hilbertClassField F) v x = 1 := by
  obtain ⟨c, hc, hc'⟩ := exists_valuation_eq_of_principal hπ x
  have hval (w : HeightOneSpectrum (𝓞 F)) :
      Valued.v (w.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 F) F c) :
        w.adicCompletion F) = w.valuation F (c : F) := by
    rw [ideleFiniteCoord_unitEmbedding]
    exact valuedAdicCompletion_eq_valuation' w (c : F)
  have h1 : IdeleGroup.ofAdicCompletion (𝓞 F) F v x *
      (IdeleGroup.unitEmbedding (𝓞 F) F c)⁻¹ ∈ ideleCongruenceSubgroup (Modulus.one F) := by
    refine mem_ideleCongruenceSubgroup_one_iff.2 fun w ↦ ?_
    rw [map_mul, map_inv, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hval]
    by_cases hw : w = v
    · subst hw
      rw [ideleFiniteCoord_ofAdicCompletion_self, hc]
      exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 x.ne_zero)
    · rw [ideleFiniteCoord_ofAdicCompletion_of_ne w hw, hc' w hw]
      simp
  have h2 : (IdeleGroup.ofAdicCompletion (𝓞 F) F v x : IdeleClassGroup (𝓞 F) F) ∈
      raySubgroup (Modulus.one F) := by
    rw [mk_mem_raySubgroup_iff]
    have h3 := Subgroup.mul_mem_sup h1
      (show IdeleGroup.unitEmbedding (𝓞 F) F c ∈ IdeleGroup.principalSubgroup (𝓞 F) F from
        ⟨c, rfl⟩)
    rwa [inv_mul_cancel_right] at h3
  rw [← range_ideleClassNormMap_rayClassField] at h2
  have h3 := (globalArtinMap_eq_zero_iff F (hilbertClassField F) (hilbertClassField F).val _).2 h2
  rw [globalArtinMap_local] at h3
  exact h3

/-- **Principal primes split completely in the Hilbert class field**: an automorphism stabilizing a
place above a principal prime is trivial. -/
theorem eq_one_of_mem_stabilizer_of_principal (w : HeightOneSpectrum (𝓞 (hilbertClassField F)))
    {π : 𝓞 F} (hπ : (w.under (𝓞 F)).asIdeal = Ideal.span {π}) {σ : Gal(hilbertClassField F/F)}
    (hσ : σ ∈ MulAction.stabilizer Gal(hilbertClassField F/F) w.asIdeal) : σ = 1 := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have h1 : Abelianization.of σ ∈
      (localArtinAt F (hilbertClassField F) (w.under (𝓞 F))).range := by
    rw [range_localArtinAt (w.under (𝓞 F)) w]
    exact ⟨σ, hσ, rfl⟩
  obtain ⟨x, hx⟩ := h1
  rw [localArtinAt_hilbertClassField_eq_one hπ] at hx
  have h2 : σ ∈ commutator Gal(hilbertClassField F/F) := by
    rw [← Abelianization.ker_of]
    exact hx.symm
  rwa [commutator_eq_bot, Subgroup.mem_bot] at h2

end SectionConjecture.Standard
