import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-! # Valuation compatibility of the factors above a rational prime -/

namespace SectionConjecture.Standard.BrauerSupport

open IsLocalRing TauCeti ValuativeRel

noncomputable section

private theorem exists_padic_pow_root (p : ℕ) [Fact p.Prime] {q n : ℕ}
    (hq : ¬ p ∣ q) (hn : ¬ p ∣ n) :
    ∃ x : ℚ_[p], x ^ n = (q : ℚ_[p]) ^ (p - 1) := by
  let R := 𝒪[ℚ_[p]]
  have hp := (Fact.out : p.Prime)
  have hchar : ringChar 𝓀[ℚ_[p]] = p :=
    (natCastValuation_ne_zero_iff_ringChar_eq ℚ_[p] hp (Nat.cast_ne_zero.mpr hp.ne_zero)).mp
      (by rw [Padic.natCastValuation_self]; exact one_ne_zero)
  let : CharP 𝓀[ℚ_[p]] p := ringChar.of_eq hchar
  let : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite _
  have hq' : (q : 𝓀[ℚ_[p]]) ≠ 0 := (CharP.cast_eq_zero_iff _ p q).not.mpr hq
  have hqpow : (q : 𝓀[ℚ_[p]]) ^ (p - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, Padic.natCard_residueField] using
      FiniteField.pow_card_sub_one_eq_one (q : 𝓀[ℚ_[p]]) hq'
  have hnUnit : IsUnit (n : R) := isUnit_natCast_iff_not_dvd.mpr
    (by simpa only [R, hchar] using hn)
  have he : residue R (1 : R) ^ n = residue R ((q : R) ^ (p - 1)) := by
    simpa [R] using hqpow.symm
  obtain ⟨x, hx, _⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    hnUnit (isUnit_one : IsUnit (1 : R)) he
  exact ⟨x, by simpa using congrArg (Subring.subtype R) hx⟩

/-- A nonarchimedean local field of characteristic zero containing `ℚ_[p]` has residue
characteristic `p`. For the local terms in Brauer reciprocity, see Milne, *Class Field Theory*,
Chapter VIII, Theorem 4.2. -/
theorem residueChar (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : CharP 𝓀[F] p := by
  let q := ringChar 𝓀[F]
  have hp := (Fact.out : p.Prime)
  have hq : q.Prime := CharP.prime_ringChar _
  by_cases hpq : q = p
  · exact ringChar.of_eq hpq
  exfalso
  have hq' : ¬ p ∣ q := fun h ↦ hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one).symm
  let a := q ^ (p - 1)
  have ha : (a : F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
  let v := natCastValuation F a ha
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro h
    exact ((natCastValuation_eq_zero_iff_not_dvd F a ha).mp h)
      (dvd_pow_self q (Nat.sub_ne_zero_of_lt hp.one_lt))
  let n := p * (v + 1) + 1
  have hn : v < n := (Nat.lt_succ_self v).trans_le
    ((Nat.le_mul_of_pos_left (v + 1) hp.pos).trans (Nat.le_succ _))
  have hnp : ¬ p ∣ n := fun h ↦ hp.ne_one
    (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_right p (v + 1))).mpr h))
  obtain ⟨x, hx⟩ := exists_padic_pow_root p hq' hnp
  let y := algebraMap ℚ_[p] F x
  have hy : y ^ n = (a : F) := by
    simpa [y, a] using congrArg (algebraMap ℚ_[p] F) hx
  have hy₀ : y ≠ 0 := by
    intro h
    exact ha (by simpa [h, (Nat.zero_lt_of_lt hn).ne'] using hy.symm)
  let u := Units.mk0 y hy₀
  have hu : u ^ n = Units.mk0 (a : F) ha := Units.ext (by simpa [u] using hy)
  let z := (normalizedValuation F u).toAdd
  have he : (n : ℤ) * z = (v : ℤ) := by
    simpa only [map_pow, toAdd_pow, nsmul_eq_mul, toAdd_normalizedValuation_natCast]
      using congrArg (fun t : Fˣ ↦ (normalizedValuation F t).toAdd) hu
  have hv' : (0 : ℤ) < v := by exact_mod_cast hv
  have hn' : (v : ℤ) < n := by exact_mod_cast hn
  by_cases hz : 0 < z
  · have h := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (Int.natCast_nonneg n)
    rw [mul_one, he] at h
    exact hn'.not_ge h
  · have h := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (le_of_not_gt hz)
    rw [he] at h
    exact hv'.not_ge h

end

end SectionConjecture.Standard.BrauerSupport

namespace SectionConjecture.Standard.BrauerSupport

open IsLocalRing TauCeti ValuativeRel

noncomputable section

private theorem maps_padicInteger (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F]
    [Algebra ℚ_[p] F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a : 𝒪[ℚ_[p]]) : algebraMap ℚ_[p] F (a : ℚ_[p]) ∈ 𝒪[F] := by
  let α := algebraMap ℚ_[p] F
  let R := 𝒪[ℚ_[p]]
  let y := α (a : ℚ_[p])
  by_contra ha
  have hy : y ≠ 0 := by
    intro h
    apply ha
    change y ∈ 𝒪[F]
    rw [h]
    exact Subring.zero_mem _
  let yᵤ := Units.mk0 y hy
  let z := (normalizedValuation F yᵤ).toAdd
  have hz : z < 0 :=
    lt_of_not_ge fun h ↦ ha ((mem_integer_iff_toAdd_normalizedValuation_nonneg yᵤ).mpr h)
  have hp := (Fact.out : p.Prime)
  have hp₀ : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let e := natCastValuation F p hp₀
  let : CharP 𝓀[F] p := residueChar p F
  have he : 0 < e := Nat.pos_of_ne_zero ((natCastValuation_ne_zero_iff_ringChar_eq F hp hp₀).mpr
    (ringChar.eq 𝓀[F] p))
  let n := p * (e + 1) + 1
  have hen : e < n := (Nat.lt_succ_self e).trans_le
    ((Nat.le_mul_of_pos_left (e + 1) hp.pos).trans (Nat.le_succ _))
  have hn : ¬ p ∣ n := fun h ↦ hp.ne_one
    (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_right p (e + 1))).mpr h))
  let w : Fˣ := Units.mk0 (p : F) hp₀ * yᵤ ^ n
  have hw : (normalizedValuation F w).toAdd = (e : ℤ) + (n : ℤ) * z := by
    simp only [w, map_mul, map_pow, toAdd_mul, toAdd_pow,
      nsmul_eq_mul, toAdd_normalizedValuation_natCast, e, z]
  have hwneg : (normalizedValuation F w).toAdd < 0 := by
    have h := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (Int.natCast_nonneg n)
    simp only [mul_neg, mul_one] at h
    have hen' : (e : ℤ) < n := by exact_mod_cast hen
    rw [hw]
    omega
  have hwval : 1 < valuation F (w : F) := by
    refine lt_of_not_ge fun h ↦ hwneg.not_ge ?_
    exact (mem_integer_iff_toAdd_normalizedValuation_nonneg w).mp
      ((Valuation.mem_integer_iff _ _).mpr h)
  let c : R := 1 + (p : R) * a ^ n
  let : CharP 𝓀[ℚ_[p]] p := residueChar p ℚ_[p]
  have hc : residue R c = 1 := by
    simp [c, R]
  have hnUnit : IsUnit (n : R) := isUnit_natCast_iff_not_dvd.mpr
    (by simpa only [R, ringChar.eq 𝓀[ℚ_[p]] p] using hn)
  obtain ⟨b, hb, _⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq
    hnUnit (isUnit_one : IsUnit (1 : R)) (by simpa using hc.symm)
  have hb' : (α (b : ℚ_[p])) ^ n = 1 + (w : F) := by
    simpa [R, c, w, yᵤ, y] using congrArg (α.comp R.subtype) hb
  have hval : valuation F (1 + (w : F)) = valuation F (w : F) :=
    (valuation F).map_add_eq_of_lt_right (by simpa only [map_one] using hwval)
  have hb₀ : α (b : ℚ_[p]) ≠ 0 := by
    intro h
    rw [← hb', h, zero_pow (Nat.zero_lt_of_lt hen).ne', map_zero] at hval
    exact ((valuation F).ne_zero_iff.mpr w.ne_zero) hval.symm
  let bᵤ := Units.mk0 (α (b : ℚ_[p])) hb₀
  have hval' : valuation F ((bᵤ ^ n : Fˣ) : F) = valuation F (w : F) := by
    simpa only [Units.val_pow_eq_pow_val, bᵤ, Units.val_mk0, hb'] using hval
  have heq : (normalizedValuation F (bᵤ ^ n)).toAdd = (normalizedValuation F w).toAdd := by
    rw [toAdd_normalizedValuation_eq_neg_log, toAdd_normalizedValuation_eq_neg_log, hval']
  rw [map_pow, toAdd_pow, nsmul_eq_mul, hw] at heq
  have hdvd : (n : ℤ) ∣ (e : ℤ) :=
    ⟨(normalizedValuation F bᵤ).toAdd - z, by rw [mul_sub, heq, add_sub_cancel_right]⟩
  exact hen.not_ge (Nat.le_of_dvd he (Int.natCast_dvd_natCast.mp hdvd))

/-- The valuation of a nonarchimedean local field of characteristic zero containing `ℚ_[p]`
induces the `p`-adic valuation on that subfield. -/
theorem padicExtension (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ValuativeExtension ℚ_[p] F := by
  let v := valuation ℚ_[p]
  let w := (valuation F).comap (algebraMap ℚ_[p] F)
  let : CharP 𝓀[F] p := residueChar p F
  have hp := (Fact.out : p.Prime)
  have hpF : valuation F (p : F) < 1 := by
    have h : ¬ IsUnit (p : 𝒪[F]) := by
      rw [isUnit_natCast_iff_not_dvd, ringChar.eq 𝓀[F] p]
      exact not_not_intro dvd_rfl
    simpa only [Subring.coe_natCast] using (Valuation.Integer.not_isUnit_iff_valuation_lt_one
      (v := valuation F)).mp h
  have hw : w.IsNontrivial := (Valuation.isNontrivial_iff_exists_lt_one w).mpr
    ⟨p, Nat.cast_ne_zero.mpr hp.ne_zero, by simpa [w] using hpF⟩
  have hle : v.valuationSubring ≤ w.valuationSubring := fun x hx ↦
    maps_padicInteger p F ⟨x, hx⟩
  let : Ring.KrullDimLE 1 v.valuationSubring := inferInstanceAs (Ring.KrullDimLE 1 𝒪[ℚ_[p]])
  have heq : v.valuationSubring = w.valuationSubring :=
    ValuationSubring.eq_of_le_of_ne_top (A := v.valuationSubring) hle fun h ↦
      ((Valuation.valuationSubring_eq_top_iff w).mp h) hw
  have hvw : w.IsEquiv v := (Valuation.isEquiv_iff_valuationSubring _ _).mpr heq.symm
  exact ⟨fun a b ↦ (valuation F).vle_iff_le.trans ((hvw a b).trans (v.vle_iff_le).symm)⟩

/-- An abstract extension of `ℚ_[p]` that is a nonarchimedean local field is finite-dimensional. -/
theorem finiteDimensional_padic (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F]
    [Algebra ℚ_[p] F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    FiniteDimensional ℚ_[p] F := by
  let : ValuativeExtension ℚ_[p] F := padicExtension p F
  exact finite_of_valuativeExtension ℚ_[p] F

end

end SectionConjecture.Standard.BrauerSupport
