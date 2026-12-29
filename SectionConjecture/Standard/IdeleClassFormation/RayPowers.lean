import SectionConjecture.Standard.IdeleClassFormation.FiniteUnitsOutside
import SectionConjecture.Ported.TauCeti.NumberField.Global.Ideles.OfUnits
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Open

/-!
# Deep ray subgroups modulo units away from S

Take every real place and a sufficiently high power of the product of the
rational primes in S. An idèle congruent to one for this modulus admits an
n-th root at every place above S and at every infinite place. The remaining
factor belongs to the kernel of projection onto the S-idèles.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField IsDedekindDomain HeightOneSpectrum TauCeti TauCeti.GlobalNumberFields

variable (S : Finset ℕ) (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n]

private theorem exists_unitFiltration_le_pow (v : HeightOneSpectrum (𝓞 F)) :
    ∃ i, unitFiltration (v.adicCompletion F) i ≤ (powMonoidHom n).range := by
  have hn : (n : v.adicCompletion F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  obtain ⟨i, -, hi⟩ := hasBasis_nhds_one_unitFiltration.mem_iff.mp
    ((isOpen_range_powMonoidHom hn).mem_nhds (Subgroup.one_mem _))
  exact ⟨i, hi⟩

local notation "J" => IdeleGroup (𝓞 F) F

private theorem exists_deep_modulus :
    ∃ 𝔪 : Modulus F, (𝔪.support : Set _) = placesAboveS F S ∧
      (∀ w, w ∈ 𝔪.infinitePart) ∧ ∀ v ∈ 𝔪.support,
        unitFiltration (v.adicCompletion F) (𝔪.exponent v) ≤ (powMonoidHom n).range := by
  let d := ∏ p ∈ S.filter Nat.Prime, (p : 𝓞 F)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  let I := Ideal.span ({d} : Set (𝓞 F))
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hd
  let m : Modulus F := { narrowModulus F with finitePart := I, finitePart_ne_bot := hI }
  choose i hi using exists_unitFiltration_le_pow F n
  let k := m.support.sup i + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  let 𝔪 : Modulus F :=
    { narrowModulus F with finitePart := I ^ k, finitePart_ne_bot := pow_ne_zero _ hI }
  have hs (v : HeightOneSpectrum (𝓞 F)) : v ∈ 𝔪.support ↔ v ∈ m.support := by
    rw [Modulus.mem_support_iff, Modulus.mem_support_iff]
    change v.asIdeal ∣ I ^ k ↔ v.asIdeal ∣ I
    exact ⟨v.prime.dvd_of_dvd_pow, fun h ↦ dvd_pow h hk⟩
  refine ⟨𝔪, ?_, mem_narrowModulus_infinitePart, ?_⟩
  · ext v
    rw [Finset.mem_coe, hs, Modulus.mem_support_iff, Ideal.dvd_iff_le]
    exact Ideal.span_singleton_le_iff_mem _
  intro v hv
  have hv' := (hs v).mp hv
  have hkv : k ≤ 𝔪.exponent v := (𝔪.pow_dvd_finitePart_iff_le_exponent v).mp
    (pow_dvd_pow_of_dvd ((m.mem_support_iff v).mp hv') k)
  exact (unitFiltration_antitone ((Finset.le_sup hv').trans
    ((Nat.le_succ _).trans hkv))).trans (hi v)

omit [NumberField F] in
open InfinitePlace.Completion in
private theorem infinite_power (w : InfinitePlace F) (x : w.Completionˣ)
    (h : ∀ hw : w.IsReal, 0 < extensionEmbeddingOfIsReal hw x) :
    ∃ z : w.Completionˣ, z ^ n = x := by
  have hn := NeZero.ne n
  suffices ∃ y : w.Completion, y ^ n = x by
    obtain ⟨y, hy⟩ := this
    have hy' : y ≠ 0 := fun he ↦ x.ne_zero (by rw [← hy, he, zero_pow hn])
    exact ⟨Units.mk0 y hy', Units.ext hy⟩
  rcases w.isReal_or_isComplex with hw | hw
  · let e := extensionEmbeddingOfIsReal hw
    obtain ⟨y, hy⟩ := surjective_extensionEmbeddingOfIsReal hw (e x ^ ((n : ℝ)⁻¹))
    refine ⟨y, e.injective ?_⟩
    rw [map_pow, show e y = _ from hy, Real.rpow_inv_natCast_pow (h hw).le hn]
  · let e := ringEquivComplexOfIsComplex hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x) (Nat.pos_of_ne_zero hn)
    exact ⟨e.symm z, e.injective (by rw [map_pow, e.apply_symm_apply, hz])⟩

private theorem exists_power_mod_unitsOutsideAt {𝔪 : Modulus F}
    (hs : (𝔪.support : Set _) = placesAboveS F S)
    (hi : ∀ w, w ∈ 𝔪.infinitePart) (hf : ∀ v ∈ 𝔪.support,
      unitFiltration (v.adicCompletion F) (𝔪.exponent v) ≤ (powMonoidHom n).range)
    {x : J} (hx : x ∈ ideleCongruenceSubgroup 𝔪) :
    ∃ y : J, x / y ^ n ∈ unitsOutsideAt S F := by
  classical
  have hfi (v : 𝔪.support) : ∃ z : (v.val.adicCompletion F)ˣ, z ^ n = v.val.ideleFiniteCoord x :=
    hf _ v.2 (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v.val)
  choose t ht using hfi
  choose u hu using fun w ↦ infinite_power F n w (w.ideleInfiniteCoord x) fun hw ↦
    (mem_ideleCongruenceSubgroup_iff.mp hx).2.2 ⟨w, hw⟩ (hi _)
  let z (v : HeightOneSpectrum (𝓞 F)) : (v.adicCompletion F)ˣ :=
    if hv : v ∈ 𝔪.support then t ⟨v, hv⟩ else 1
  have hz : ∀ᶠ v in Filter.cofinite, z v ∈ (v.adicCompletionIntegers F).units :=
    𝔪.support.eventually_cofinite_notMem.mono fun v hv ↦ by simp only [z, dite_eq_right hv, one_mem]
  let y := ideleOfUnits u z hz
  refine ⟨y, (mem_unitsOutsideAt_iff S ℚ F _).mpr ⟨?_, ?_⟩⟩
  · refine mem_sIdeles_iff.mpr fun v hv ↦ ?_
    have h : v ∉ 𝔪.support := by
      change v ∉ (𝔪.support : Set _)
      rw [hs, ← primesAbove_placesAboveS ℚ S F, mem_primesAbove_iff]
      exact hv
    have hy : v.ideleFiniteCoord y = 1 := by
      simp only [y, ideleFiniteCoord_ideleOfUnits, z, dite_eq_right h]
    rw [map_div, map_pow, hy, one_pow, div_one]
    exact ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hx v
  rw [adeleProjection_eq_one_iff, ← hs]
  constructor
  · funext w
    rw [← InfinitePlace.coe_ideleInfiniteCoord, map_div, map_pow,
      ideleInfiniteCoord_ideleOfUnits, hu, div_self', Units.val_one]
    rfl
  · intro v hv
    change v ∈ 𝔪.support at hv
    rw [← coe_ideleFiniteCoord, map_div, map_pow, ideleFiniteCoord_ideleOfUnits,
      show z v ^ n = v.ideleFiniteCoord x by simpa only [z, dite_eq_left hv] using ht ⟨v, hv⟩,
      div_self', Units.val_one]

/-- A sufficiently deep ray subgroup is contained in the product of the
n-th powers and the image of the unit components away from S. -/
theorem exists_raySubgroup_le_pow_mul_unitsOutsideAt :
    ∃ 𝔪 : Modulus F, (𝔪.support : Set _) ⊆ placesAboveS F S ∧
      ∀ c ∈ raySubgroup 𝔪, ∃ (b : IdeleClassGroup (𝓞 F) F) (u : unitsOutsideAt S F),
        c / b ^ n = (u.val : IdeleClassGroup (𝓞 F) F) := by
  obtain ⟨𝔪, hs, hi, hf⟩ := exists_deep_modulus S F n
  refine ⟨𝔪, hs.le, ?_⟩
  intro c hc
  obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
  obtain ⟨y, hy⟩ := exists_power_mod_unitsOutsideAt S F n hs hi hf hx
  refine ⟨y, ⟨_, hy⟩, ?_⟩
  rw [QuotientGroup.mk_div, QuotientGroup.mk_pow]
  rfl

end SectionConjecture.Standard
