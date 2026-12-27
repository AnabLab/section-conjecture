import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.HenselianModelComplete
import SectionConjecture.Standard.PadicallyClosedCriterion

/-!
# Embeddings of p-adically closed fields are elementary

Prestel–Roquette, *Formally p-adic fields*, LNM 1050, Thm. 5.1, p. 86: an embedding of p-adically
closed fields of the same p-rank `d` that respects the valuations is elementary. We deduce it from
the same statement for henselian fields of characteristic zero with a `ℤ`-group as value group, the
same finite ramification index and an elementary extension of residue fields
(`exists_elementaryEmbedding_of_henselian`, after Derakhshan–Macintyre).

Let `V ⊆ W` be the valuation rings. They are henselian with `ℤ`-groups as value groups by
`isPadicallyClosed_iff`. As the p-ranks agree, `W = V + p W` (`isPValuation_iff_isDenseMod`). Hence
the residue fields, which are finite, are equal (`IsDenseMod.exists_residue_eq`), and there are
equally many values in `[|p|, 1)` (`IsDenseMod.natCard_valuation_le_lt_one_eq`).
-/

open IsLocalRing

namespace SectionConjecture.Standard

open FundamentalInequality

/-- The residue field of a p-valuation is finite. -/
theorem IsPValuation.finite_residueField {p d : ℕ} (hp : p.Prime) {K : Type*} [Field K]
    {V : ValuationSubring K} (hV : IsPValuation p d V) : Finite (ResidueField V) := by
  obtain ⟨_, hu⟩ := finite_and_not_isUnit_of_natCard_eq hp hV.pos hV.card_quotient
  have hle : Ideal.span {(p : V)} ≤ maximalIdeal V := by
    rwa [Ideal.span_le, Set.singleton_subset_iff]
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)

section Extension

variable {p : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
  {W : ValuationSubring L}

/-- If `W = V + p W` with `p` a nonunit, every element of the residue field of `W` comes from
`V`. -/
theorem IsDenseMod.exists_residue_eq (h : IsDenseMod p V W) (hVW : W.comap (algebraMap K L) = V)
    (hpW : ¬ IsUnit (p : W)) (z : ResidueField W) :
    ∃ x : V, residue W (toMap hVW x) = z := by
  obtain ⟨z, rfl⟩ := residue_surjective z
  obtain ⟨a, ha, y, hy, hz⟩ := h z z.2
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  have : z - toMap hVW ⟨a, ha⟩ = (p : W) * ⟨y, hy⟩ := Subtype.ext (by
    change (z : L) - algebraMap K L a = p * y
    rw [hz]; ring)
  rw [this]
  exact Ideal.mul_mem_right _ _ hpW

/-- If `W = V + p W`, then `V` and `W` have the same number of values in `[|p|, 1)`: an element of
`W` of value larger than `|p|` has the same value as the elements of `V` congruent to it. -/
theorem IsDenseMod.natCard_valuation_le_lt_one_eq (h : IsDenseMod p V W)
    (hVW : W.comap (algebraMap K L) = V) :
    Nat.card {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1} =
      Nat.card {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1} := by
  choose r hr using V.valuation_surjective
  have hle (x y : K) := valuation_algebraMap_le_iff hVW x y
  have hlt (x y : K) := valuation_algebraMap_lt_iff hVW x y
  have hmem (γ : {γ : V.ValueGroup | V.valuation (p : K) ≤ γ ∧ γ < 1}) :
      W.valuation (algebraMap K L (r γ)) ∈
        {γ : W.ValueGroup | W.valuation (p : L) ≤ γ ∧ γ < 1} := by
    refine ⟨?_, ?_⟩
    · rw [← map_natCast (algebraMap K L), hle, hr]
      exact γ.2.1
    · rw [← map_one W.valuation, ← map_one (algebraMap K L), hlt, hr, map_one]
      exact γ.2.2
  refine Nat.card_eq_of_bijective (fun γ ↦ ⟨_, hmem γ⟩) ⟨fun γ δ hγδ ↦ Subtype.ext ?_, ?_⟩
  · have := (valuation_algebraMap_eq_iff hVW _ _).1 (congrArg Subtype.val hγδ)
    rwa [hr, hr] at this
  · rintro ⟨γ, hγ1, hγ2⟩
    -- an element of `K` with value `γ`
    obtain ⟨a, ha⟩ : ∃ a : K, W.valuation (algebraMap K L a) = γ := by
      rcases hγ1.eq_or_lt with h1 | h1
      · exact ⟨p, by rw [map_natCast, h1]⟩
      · obtain ⟨z, rfl⟩ := W.valuation_surjective γ
        obtain ⟨a, -, y, hy, hz⟩ := h z ((W.valuation_le_one_iff z).1 hγ2.le)
        refine ⟨a, Valuation.map_eq_of_sub_lt _ ?_⟩
        rw [Valuation.map_sub_swap, sub_eq_iff_eq_add'.2 hz, map_mul]
        exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff y).2 hy)).trans_lt h1
    have hγ : V.valuation (p : K) ≤ V.valuation a ∧ V.valuation a < 1 := by
      refine ⟨(hle _ _).1 (by rwa [map_natCast, ha]), ?_⟩
      rw [← map_one V.valuation, ← hlt, map_one, map_one, ha]
      exact hγ2
    refine ⟨⟨_, hγ⟩, Subtype.ext ?_⟩
    exact ((valuation_algebraMap_eq_iff hVW _ _).2 (hr _)).trans ha

end Extension

open FirstOrder
open scoped FirstOrder

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- **Prestel–Roquette, Thm. 5.1.** For p-adically closed `K ⊆ L` of the same p-rank with
`V = W ∩ K`, the inclusion is elementary in the language of rings. -/
theorem exists_elementaryEmbedding_algebraMap (p : ℕ) [Fact p.Prime] {d : ℕ}
    {K L : Type} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
    {W : ValuationSubring L} (hV : IsPadicallyClosed p d V) (hW : IsPadicallyClosed p d W)
    (hVW : W.comap (algebraMap K L) = V) :
    ∃ f : K ↪ₑ[Language.ring] L, ∀ a, f a = algebraMap K L a := by
  have hp := (Fact.out : p.Prime)
  have := hV.1.charZero
  have := hW.1.charZero
  obtain ⟨_, hZV⟩ := (isPadicallyClosed_iff p hV.1).1 hV
  obtain ⟨_, hZW⟩ := (isPadicallyClosed_iff p hW.1).1 hW
  have := hV.1.finite_residueField hp
  have := hW.1.finite_residueField hp
  have := (finite_and_not_isUnit_of_natCard_eq hp hV.1.pos hV.1.card_quotient).1
  obtain ⟨_, hpW⟩ := finite_and_not_isUnit_of_natCard_eq hp hW.1.pos hW.1.card_quotient
  have hd := (isPValuation_iff_isDenseMod hp hV.1 hVW).1 hW.1
  have hi (x : K) : x ∈ V ↔ algebraMap K L x ∈ W := by rw [← hVW, ValuationSubring.mem_comap]
  -- the residue fields are equal
  have := isLocalHom_toMap hVW
  let e := RingEquiv.ofBijective (ResidueField.map (toMap hVW)) ⟨RingHom.injective _, fun z ↦ by
    obtain ⟨x, hx⟩ := hd.exists_residue_eq hVW hpW z
    exact ⟨residue V x, hx⟩⟩
  exact exists_elementaryEmbedding_of_henselian p V W (hV.1.valuation_natCast_lt_one hp)
    (hW.1.valuation_natCast_lt_one hp)
    (by simpa using finite_valuation_le_of_finite_quotient (x := (p : V)))
    (by simpa using finite_valuation_le_of_finite_quotient (x := (p : W)))
    (hd.natCard_valuation_le_lt_one_eq hVW) hZV hZW (algebraMap K L) hi
    ⟨(FirstOrder.Ring.languageEquivEquivRingEquiv.symm e).toElementaryEmbedding, fun _ ↦ rfl⟩

end SectionConjecture.Standard
