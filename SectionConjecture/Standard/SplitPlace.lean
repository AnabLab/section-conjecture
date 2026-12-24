import SectionConjecture.AbelianVarieties.GoodReduction
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Places of a number field above a completely split prime

For an embedding `σ : K → ℂ_p` that lands in `ℚ_p`, the place of `σ` has completion `ℚ_p`.
Its valuation ring `placeSubring p σ` is a discrete valuation ring with residue field `𝔽_p`.
Used for the choice of `p` in §5 (`splitglobal.tex` l.24–34), where `p` splits completely in `K`.
-/

namespace SectionConjecture.Standard

open scoped NNReal

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {σ : K →+* ℂ_[p]}

/-- `𝓞_ℂ_p` is the closed unit ball of `ℂ_p`. -/
theorem mem_padicComplexInt_iff (z : ℂ_[p]) : z ∈ PadicComplexInt p ↔ ‖z‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, PadicComplex.norm_eq_norm]
  exact (@Valued.toNormedField.norm_le_one_iff ℂ_[p] _ ℝ≥0 _ _ _ z).symm

/-- The valuation ring of the place of `σ` is `{x | ‖σ x‖ ≤ 1}`. -/
theorem mem_placeSubring_iff (x : K) : x ∈ placeSubring p σ ↔ ‖σ x‖ ≤ 1 :=
  mem_padicComplexInt_iff (σ x)

/-- The norm of `ℂ_p` extends that of `ℚ_p`. -/
theorem norm_algebraMap_padic (y : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] y‖ = ‖y‖ := by
  exact PadicComplex.norm_extends' p y

/-- An element of norm one is a unit of the valuation ring. -/
theorem isUnit_of_norm_eq_one {x : placeSubring p σ} (h : ‖σ x‖ = 1) : IsUnit x := by
  have hx0 : (x : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at h
    exact zero_ne_one h
  have hinv : (x : K)⁻¹ ∈ placeSubring p σ := by
    rw [mem_placeSubring_iff, map_inv₀, norm_inv, h, inv_one]
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- A unit of the valuation ring has norm one. -/
theorem norm_eq_one_of_isUnit {x : placeSubring p σ} (h : IsUnit x) : ‖σ x‖ = 1 := by
  obtain ⟨u, rfl⟩ := h
  have h1 := (mem_placeSubring_iff _).mp (u : placeSubring p σ).2
  have h2 := (mem_placeSubring_iff _).mp ((u⁻¹ : (placeSubring p σ)ˣ) : placeSubring p σ).2
  have h3 : ((u : placeSubring p σ) : K) * ((u⁻¹ : (placeSubring p σ)ˣ) : placeSubring p σ) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h4 : ‖σ ((u : placeSubring p σ) : K)‖ * ‖σ (((u⁻¹ : (placeSubring p σ)ˣ) :
      placeSubring p σ) : K)‖ = 1 := by
    rw [← norm_mul, ← map_mul, h3, map_one, norm_one]
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (σ ((u : placeSubring p σ) : K)))
  rw [h4, mul_one] at h5
  exact le_antisymm h1 h5

/-- `‖σ p‖ = p⁻¹`. -/
theorem norm_natCast_prime : ‖σ (p : K)‖ = (p : ℝ)⁻¹ := by
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap_padic,
    Padic.norm_p]

variable (hσ : Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]))
include hσ

/-- At a place with image in `ℚ_p`, the norms of nonzero elements are integral powers of `p`. -/
theorem exists_norm_eq_zpow {x : K} (hx : x ≠ 0) : ∃ m : ℤ, ‖σ x‖ = (p : ℝ) ^ (-m) := by
  obtain ⟨y, hy⟩ := hσ ⟨x, rfl⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (σ.injective (by rw [← hy, map_zero, map_zero]))
  exact ⟨y.valuation, by rw [← hy, norm_algebraMap_padic, Padic.norm_eq_zpow_neg_valuation hy0]⟩

/-- At the place of an embedding `σ : K → ℂ_p` with image in `ℚ_p`, the
valuation ring is a discrete valuation ring: `x ↦ v_p(σ x)` is a valuation of `K` with values in
`ℤ`, `p` has valuation one, and the valuation ring of a discrete valuation is a discrete
valuation ring. J.-P. Serre, *Local Fields*, Springer, 1979, Chapter I, §1, Proposition 2. -/
theorem isDiscreteValuationRing_placeSubring : IsDiscreteValuationRing (placeSubring p σ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpK : (p : K) ≠ 0 := by
    intro h
    have := norm_natCast_prime (σ := σ)
    rw [h, map_zero, norm_zero] at this
    exact (inv_pos.mpr hp0).ne' this.symm
  have hpO : (p : K) ∈ placeSubring p σ := by
    rw [mem_placeSubring_iff, norm_natCast_prime]
    exact inv_le_one_of_one_le₀ hp1.le
  -- valuations of nonzero elements of `O` are nonnegative integers
  have hnonneg : ∀ {x : K}, x ≠ 0 → x ∈ placeSubring p σ → ∃ m : ℕ, ‖σ x‖ = ((p : ℝ)⁻¹) ^ m := by
    intro x hx hxO
    obtain ⟨m, hm⟩ := exists_norm_eq_zpow hσ hx
    have hle := (mem_placeSubring_iff x).mp hxO
    rw [hm] at hle
    have hm0 : 0 ≤ m := by
      by_contra h
      have : (1 : ℝ) < (p : ℝ) ^ (-m) := one_lt_zpow₀ hp1 (by omega)
      linarith
    refine ⟨m.toNat, ?_⟩
    rw [hm, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg hm0, zpow_neg]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨(p : K), hpO⟩, ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩, fun {x} hx ↦ ?_⟩
  · have := norm_eq_one_of_isUnit hu
    rw [norm_natCast_prime] at this
    have : (p : ℝ) = 1 := by simpa using this
    linarith
  · have hn : ‖σ (p : K)‖ = ‖σ (a : K)‖ * ‖σ (b : K)‖ := by
      rw [← norm_mul, ← map_mul]
      exact congrArg (fun z : placeSubring p σ ↦ ‖σ (z : K)‖) hab
    have ha0 : (a : K) ≠ 0 := by
      intro h
      rw [h, map_zero, norm_zero, zero_mul, norm_natCast_prime] at hn
      exact (inv_pos.mpr hp0).ne' hn
    have hb0 : (b : K) ≠ 0 := by
      intro h
      rw [h, map_zero, norm_zero, mul_zero, norm_natCast_prime] at hn
      exact (inv_pos.mpr hp0).ne' hn
    obtain ⟨m, hm⟩ := hnonneg ha0 a.2
    obtain ⟨n, hn'⟩ := hnonneg hb0 b.2
    rw [norm_natCast_prime, hm, hn', ← pow_add] at hn
    have hmn : m + n = 1 := by
      have h := pow_right_injective₀ (inv_pos.mpr hp0) (inv_lt_one_of_one_lt₀ hp1).ne
      exact (h (by simpa using hn.symm))
    rcases Nat.eq_zero_or_pos m with h | h
    · left; exact isUnit_of_norm_eq_one (by rw [hm, h, pow_zero])
    · right; exact isUnit_of_norm_eq_one (by rw [hn', show n = 0 by omega, pow_zero])
  · have hx0 : (x : K) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    obtain ⟨m, hm⟩ := hnonneg hx0 x.2
    have hpm : ((p : K) ^ m) ≠ 0 := pow_ne_zero _ hpK
    have hw : ‖σ ((x : K) / (p : K) ^ m)‖ = 1 := by
      rw [map_div₀, norm_div, hm, map_pow, norm_pow, norm_natCast_prime,
        div_self (pow_ne_zero _ (inv_pos.mpr hp0).ne')]
    have hwO : (x : K) / (p : K) ^ m ∈ placeSubring p σ := by
      rw [mem_placeSubring_iff, hw]
    refine ⟨m, (isUnit_of_norm_eq_one (x := ⟨_, hwO⟩) hw).unit, Subtype.ext ?_⟩
    change (p : K) ^ m * ((x : K) / (p : K) ^ m) = x
    rw [mul_div_cancel₀ _ hpm]

/-- At the place of an embedding `σ : K → ℂ_p` with image in `ℚ_p`, the
residue field has `p` elements: `σ` maps the valuation ring into `ℤ_p`, every element is
congruent to an integer modulo the maximal ideal, and the integers in the maximal ideal are the
multiples of `p`. J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II,
Proposition 4.3 and §8 (`e = f = 1` when the completion is `ℚ_p`). -/
theorem natCard_residueField_placeSubring :
    Nat.card (IsLocalRing.ResidueField (placeSubring p σ)) = p := by
  have hp := (Fact.out : p.Prime)
  have hpm : ((p : placeSubring p σ)) ∈ IsLocalRing.maximalIdeal (placeSubring p σ) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h := norm_eq_one_of_isUnit hu
    rw [show (((p : placeSubring p σ)) : K) = (p : K) by simp, norm_natCast_prime] at h
    have : (p : ℝ) = 1 := by simpa using h
    exact hp.one_lt.ne' (by exact_mod_cast this)
  have : CharP (IsLocalRing.ResidueField (placeSubring p σ)) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (IsLocalRing.residue (placeSubring p σ)),
        IsLocalRing.residue_eq_zero_iff]
      exact hpm)
  let f := ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField (placeSubring p σ))
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨y, hy⟩ := hσ ⟨(x : K), rfl⟩
    have hy1 : ‖y‖ ≤ 1 := by
      rw [← norm_algebraMap_padic, hy]
      exact (mem_placeSubring_iff _).mp x.2
    obtain ⟨a, -, ha⟩ := PadicInt.exists_mem_range (⟨y, hy1⟩ : ℤ_[p])
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at ha
    refine ⟨(a : ZMod p), ?_⟩
    rw [map_natCast, ← map_natCast (IsLocalRing.residue (placeSubring p σ)), ← sub_eq_zero,
      ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff]
    intro hu
    have h := norm_eq_one_of_isUnit hu
    have h' : σ (((a : placeSubring p σ) - x : placeSubring p σ) : K) =
        algebraMap ℚ_[p] ℂ_[p] ((a : ℚ_[p]) - y) := by
      simp [hy]
    rw [h', norm_algebraMap_padic, norm_sub_rev] at h
    have ha' : ‖y - (a : ℚ_[p])‖ < 1 := ha
    linarith
  exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective, hsurj⟩).symm).trans (Nat.card_zmod p)

end SectionConjecture.Standard
