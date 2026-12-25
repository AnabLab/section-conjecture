import SectionConjecture.PartI.PointSection

/-!
# Two steps towards the place of a local point

For `exists_valuationSubring_comap_eq_of_algHom` (`PartI/LocalPointPlace.lean`).

* `comap_algebraMap_eq_of_mem_nonunits_iff`: a valuation subring of an extension of a number
  field `K` whose maximal ideal meets `𝓞 K` in the prime `w` restricts to the valuation subring
  `(𝓞 K)_w` of `K`.
* `exists_mem_fixingSubgroup_res_eq`: if `K` is algebraically closed in `F ⊆ E ⊆ Ω` (and has
  characteristic zero), restriction `Gal(Ω/E) → G_K` is onto.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain NumberField ValuationSubring

/-- Let `W` be a valuation subring of a field `M ⊇ K`, `K` a number field, such that
`𝓞 K ∩ m_W` is the prime `w`. Then `W ∩ K` is the valuation subring `(𝓞 K)_w` of `w`: it contains
the localization of `𝓞 K` at `w`, a discrete valuation ring, and it is not `K`. -/
theorem comap_algebraMap_eq_of_mem_nonunits_iff {K M : Type*} [Field K] [NumberField K]
    [Field M] [Algebra K M] (w : HeightOneSpectrum (𝓞 K)) (W : ValuationSubring M)
    (hwW : ∀ r : 𝓞 K, r ∈ w.asIdeal ↔ algebraMap K M (r : K) ∈ W.nonunits) :
    W.comap (algebraMap K M) = (w.valuation K).valuationSubring := by
  have hint : ∀ r : 𝓞 K, algebraMap K M (r : K) ∈ W := fun r => by
    have hr : IsIntegral ℤ (algebraMap K M (r : K)) :=
      (RingOfIntegers.isIntegral_coe r).map (IsScalarTower.toAlgHom ℤ K M)
    let φ : ℤ →+* W.toSubring := Int.castRingHom _
    exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq φ (RingHom.id M) (RingHom.ext fun _ => by simp [φ]) hr)
  have hunit : ∀ s : 𝓞 K, s ∉ w.asIdeal → (algebraMap K M (s : K))⁻¹ ∈ W := fun s hs => by
    have h := (hwW s).not.mp hs
    rw [W.mem_nonunits_iff_or, not_or, not_not] at h
    exact h.2
  have hle : HeightOneSpectrum.valuationSubringAtPrime K w ≤ W.comap (algebraMap K M) := by
    rintro x ⟨a, s, hs, rfl⟩
    rw [mem_comap, map_mul, map_inv₀]
    exact W.mul_mem _ _ (hint a) (hunit s hs)
  have hne : W.comap (algebraMap K M) ≠ ⊤ := by
    obtain ⟨r, hrw, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
    intro htop
    have h1 : ((r : K))⁻¹ ∈ W.comap (algebraMap K M) := htop ▸ trivial
    rw [mem_comap, map_inv₀] at h1
    rcases (W.mem_nonunits_iff_or.mp ((hwW r).mp hrw)) with h | h
    · rw [map_eq_zero, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)] at h
      exact hr0 h
    · exact h h1
  rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  exact (ValuationSubring.eq_of_le_of_ne_top _ hle hne).symm

/-- Let `F ⊆ E ⊆ Ω` with `K` algebraically closed in `E`, in characteristic zero. Then
restriction to the constants maps `Gal(Ω/E)` onto `G_K`: the image is closed, and its fixed field
in `K̄` lies in `E ∩ K̄ = K` (infinite Galois theory). -/
theorem exists_mem_fixingSubgroup_res_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    [CharZero K] (E : IntermediateField F (Ω F))
    (hE : ∀ x : E, IsAlgebraic K x → x ∈ (algebraMap K E).range) (g : GK K F) :
    ∃ σ ∈ E.fixingSubgroup, res K F σ = g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let H := E.fixingSubgroup.map (res K F)
  have hclosed : IsClosed (H : Set (GK K F)) := by
    have hc : IsCompact (E.fixingSubgroup : Set Gal(Ω F / F)) :=
      (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
    simpa only [H, Subgroup.coe_map] using (hc.image (continuous_res K F)).isClosed
  have hfixed : IntermediateField.fixedField H = ⊥ := by
    refine eq_bot_iff.mpr fun c hc => ?_
    have hcE : (c : Ω F) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => ?_
      have he := (IntermediateField.mem_fixedField_iff H c).mp hc (res K F σ) ⟨σ, hσ, rfl⟩
      rw [← res_apply_coe K F σ c, he]
    have halg : IsAlgebraic K (⟨c, hcE⟩ : E) := by
      apply (isAlgebraic_algebraMap_iff (algebraMap E (Ω F)).injective).mp
      exact mem_algebraicClosure_iff.mp c.2
    obtain ⟨k, hk⟩ := hE _ halg
    refine IntermediateField.mem_bot.mpr ⟨k, Subtype.ext ?_⟩
    change algebraMap K (Ω F) k = (c : Ω F)
    rw [IsScalarTower.algebraMap_apply K E (Ω F), hk]
    rfl
  have hH : H = ⊤ := by
    calc H = (IntermediateField.fixedField H).fixingSubgroup :=
          (InfiniteGalois.fixingSubgroup_fixedField ⟨H, hclosed⟩).symm
      _ = ⊤ := by rw [hfixed, IntermediateField.fixingSubgroup_bot]
  obtain ⟨σ, hσ, hσg⟩ := Subgroup.mem_map.mp (hH ▸ Subgroup.mem_top g)
  exact ⟨σ, hσ, hσg⟩

end SectionConjecture
