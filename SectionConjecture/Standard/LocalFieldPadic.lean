import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.NumberTheory.Padics.WithVal
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.UniformRing
import TauCeti.Algebra.CharP.LocalRing

/-!
# `ℚ_ℓ` maps continuously into a local field of characteristic zero

Let `F` be a nonarchimedean local field of characteristic zero, and `ℓ` its residue
characteristic. The restriction of the valuation of `F` to `ℚ` is the `ℓ`-adic one, so the
inclusion `ℚ → F` is continuous for the `ℓ`-adic topology on `ℚ`. As `F` is complete, it extends
to a continuous ring map `ℚ_[ℓ] →+* F` (J. Neukirch, *Algebraic Number Theory*, Chapter II,
Proposition (5.2)). This is the first step of `exists_padicAlgebra_of_isNonarchimedeanLocalField`.

* `valuation_natCast_eq_one_iff`, `valuation_natCast_lt_one_iff`,
  `valuation_ratCast_le_one_iff`: the valuation of a field with a valuative relation on the
  image of `ℕ` and `ℚ`, read off the residue characteristic.
* `isEquiv_comap_ratCast`: in characteristic zero, the restriction of the valuation to `ℚ` is
  equivalent to the `ℓ`-adic valuation.
* `t2Space_of_isValuativeTopology`: a field with a valuative topology is Hausdorff.
* `continuous_ratCast_withVal`: `ℚ → F` is continuous for the `ℓ`-adic topology on `ℚ`.
* `exists_continuous_padicRingHom`: there is a continuous ring map `ℚ_[ℓ] →+* F`.
-/

open ValuativeRel Filter Topology

namespace SectionConjecture.Standard

section Valuation

variable {F : Type*} [Field F] [ValuativeRel F]

/-- A natural number has valuation `1` exactly when the residue characteristic does not divide
it: it is then a unit of `𝒪[F]`. -/
theorem valuation_natCast_eq_one_iff (n : ℕ) :
    valuation F (n : F) = 1 ↔ ¬ringChar 𝓀[F] ∣ n := by
  rw [← IsLocalRing.isUnit_natCast_iff_not_dvd,
    (Valuation.integer.integers _).isUnit_iff_valuation_eq_one]
  simp

/-- A natural number has valuation less than `1` exactly when the residue characteristic
divides it: it then lies in the maximal ideal of `𝒪[F]`. -/
theorem valuation_natCast_lt_one_iff (n : ℕ) :
    valuation F (n : F) < 1 ↔ ringChar 𝓀[F] ∣ n := by
  rw [← not_not (a := ringChar 𝓀[F] ∣ n), ← IsLocalRing.isUnit_natCast_iff_not_dvd,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  simp

/-- An integer has valuation `1` exactly when the residue characteristic does not divide it. -/
theorem valuation_intCast_eq_one_iff (n : ℤ) :
    valuation F (n : F) = 1 ↔ ¬ringChar 𝓀[F] ∣ n.natAbs := by
  rw [← valuation_natCast_eq_one_iff]
  rcases Int.natAbs_eq n with h | h <;> conv_lhs => rw [h]
  · simp
  · simp [Valuation.map_neg]

/-- In characteristic zero, a rational number has valuation at most `1` exactly when the
residue characteristic does not divide its denominator. -/
theorem valuation_ratCast_le_one_iff [CharZero F] (x : ℚ) :
    valuation F (x : F) ≤ 1 ↔ ¬ringChar 𝓀[F] ∣ x.den := by
  have hv : valuation F (x : F) * valuation F (x.den : F) = valuation F (x.num : F) := by
    rw [← map_mul]
    congr 1
    exact_mod_cast x.mul_den_eq_num
  refine ⟨fun hle hdvd ↦ ?_, fun hdvd ↦ ?_⟩
  · have hnum : valuation F (x.num : F) = 1 := (valuation_intCast_eq_one_iff _).mpr fun h ↦
      CharP.char_ne_one 𝓀[F] _ (Nat.eq_one_of_dvd_coprimes x.reduced h hdvd)
    have hden := (valuation_natCast_lt_one_iff x.den).mpr hdvd
    have h := mul_le_of_le_one_left' (a := valuation F (x.den : F)) hle
    rw [hv, hnum] at h
    exact hden.not_ge h
  · rw [(valuation_natCast_eq_one_iff _).mpr hdvd, mul_one] at hv
    rw [hv]
    exact (Valuation.mem_integer_iff _ _).mp (intCast_mem _ x.num)

/-- In characteristic zero, the restriction of the valuation of `F` to `ℚ` is equivalent to the
`ℓ`-adic valuation, where the prime `ℓ` is the residue characteristic. -/
theorem isEquiv_comap_ratCast [CharZero F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[F]) = 0) :
    ((valuation F).comap (Rat.castHom F)).IsEquiv (Rat.padicValuation ℓ) :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {x} ↦ by
    rw [Valuation.comap_apply, Rat.coe_castHom, valuation_ratCast_le_one_iff,
      Rat.padicValuation_le_one_iff, CharP.ringChar_of_prime_eq_zero Fact.out hℓ]

end Valuation

/-- A field with a valuative topology is Hausdorff: a nonzero `x` is separated from `0` by the
ball `{y | v y < v x}`. -/
theorem t2Space_of_isValuativeTopology (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsValuativeTopology K] : T2Space K := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦
    ⟨{y | valuation K y < valuation K x}, ?_, by simp⟩
  exact (IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem (by simpa using hx)

section Topology

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [CharZero F]

/-- In a field of characteristic zero with a valuative topology of rank at most one, the map
`ℚ → F` is continuous for the `ℓ`-adic topology on `ℚ`, where the prime `ℓ` is the residue
characteristic: by `isEquiv_comap_ratCast`, `v(x) < v(ℓ ^ n)` when `ℓ ^ n` divides `x`
`ℓ`-adically, and `v(ℓ) ^ n` tends to `0`. -/
theorem continuous_ratCast_withVal [IsValuativeTopology F] [IsRankLeOne F] {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[F]) = 0) :
    Continuous ((Rat.castHom F).comp (WithVal.equiv (Rat.padicValuation ℓ)).toRingHom) := by
  have : MulArchimedean (ValueGroupWithZero F) := isRankLeOne_iff_mulArchimedean.mp inferInstance
  have hlt : valuation F (ℓ : F) < 1 := (valuation_natCast_lt_one_iff ℓ).mpr
    (CharP.ringChar_of_prime_eq_zero Fact.out hℓ ▸ dvd_rfl)
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero]
  refine (IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_right_iff.mpr fun γ hγ ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hlt (Units.mk0 γ hγ)
  have hmem : {x : WithVal (Rat.padicValuation ℓ) |
      Rat.padicValuation ℓ x.ofVal < Rat.padicValuation ℓ ((ℓ : ℚ) ^ n)} ∈ 𝓝 0 := by
    rw [Valued.mem_nhds_zero]
    refine ⟨Units.mk0 (Valued.v.restrict (WithVal.toVal _ ((ℓ : ℚ) ^ n))) ?_, fun x hx ↦ ?_⟩
    · simp [(Fact.out : ℓ.Prime).ne_zero]
    · exact (Valuation.restrict_lt_iff _).mp hx
  filter_upwards [hmem] with x hx
  have h := ((isEquiv_comap_ratCast hℓ).lt_iff_lt (x := x.ofVal) (y := (ℓ : ℚ) ^ n)).mpr hx
  simp only [Valuation.comap_apply, Rat.coe_castHom, Rat.cast_natCast, map_pow] at h
  exact h.trans hn

/-- A nonarchimedean local field of characteristic zero receives a continuous ring map from
`ℚ_[ℓ]`, where the prime `ℓ` is its residue characteristic. It extends `ℚ → F`, which is
continuous for the `ℓ`-adic topology (`continuous_ratCast_withVal`), from the dense subfield
`ℚ` of `ℚ_[ℓ]` to its completion, as `F` is complete. -/
theorem exists_continuous_padicRingHom [IsNonarchimedeanLocalField F] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : (ℓ : 𝓀[F]) = 0) : ∃ φ : ℚ_[ℓ] →+* F, Continuous φ := by
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have _ : T2Space F := t2Space_of_isValuativeTopology F
  have hf := uniformContinuous_addMonoidHom_of_continuous (continuous_ratCast_withVal hℓ)
  exact ⟨IsDenseInducing.extendRingHom Padic.isUniformInducing_cast_withVal
    Padic.isDenseInducing_cast_withVal.dense hf,
    (uniformContinuous_uniformly_extend Padic.isUniformInducing_cast_withVal
      Padic.isDenseInducing_cast_withVal.dense hf).continuous⟩

end Topology

end SectionConjecture.Standard
