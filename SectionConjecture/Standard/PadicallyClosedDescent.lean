import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Basic
import SectionConjecture.Standard.PadicallyClosedCriterion
import SectionConjecture.Standard.PadicValuationCompletion
import SectionConjecture.Standard.StrongHensel

/-!
# Relatively algebraically closed subfields of p-adically closed fields

Let `L` be p-adically closed for `W`, and `K ⊆ L` a subfield that is algebraically closed in `L`.
Then `K` is p-adically closed for `V = W ∩ K`, of the same p-rank
(`isPadicallyClosed_comap_of_forall_isAlgebraic`; Prestel–Roquette, *Formally p-adic fields*,
LNM 1050, Thm. 3.4, p. 38). By the henselian criterion (`isPadicallyClosed_iff`), this follows from:

* `V` has the same p-rank as `W`, because `W = V + pⁿ W` for all `n`. In fact the elements of `W`
  that are algebraic over `ℚ` are dense modulo `pⁿ` (`exists_isAlgebraic_pow_dvd_sub`): the image
  `θ` of `z ∈ W` in the completion, a finite extension of `ℚ_p`, is a root of a polynomial over
  `ℤ_p` with `g'(θ) ≠ 0`. For `h ∈ ℤ[X]` close to `g`, the value `h(z)` is small compared with
  `h'(z)`, and Hensel's lemma gives a root of `h` in `W` close to `z`.
* `V` is henselian, because the roots in `W` of polynomials over `V` lie in `K`.
* The value group of `V` is a `ℤ`-group. Some `π ∈ K` is a uniformizer of `W`. For `a ∈ K` and a
  prime `ℓ` write `a π ^ k = u b ^ ℓ` with `b ∈ L` and a unit `u` of `W`. For a unit `u₀ ∈ V` close
  to `u`, Hensel's lemma makes `u / u₀` an `ℓ`-th power, so `a π ^ k / u₀` is an `ℓ`-th power in
  `L`, hence in `K`.
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

universe u

/-- Every polynomial over `ℤ_p` is congruent modulo `p ^ N` to a polynomial over `ℤ`. -/
theorem exists_int_polynomial_pow_dvd_sub {p : ℕ} [Fact p.Prime] (g : ℤ_[p][X]) (N : ℕ) :
    ∃ h : ℤ[X], C ((p : ℤ_[p]) ^ N) ∣ h.map (Int.castRingHom ℤ_[p]) - g := by
  obtain ⟨h, hh⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod (p ^ N)))
    ZMod.intCast_surjective (g.map (PadicInt.toZModPow N))
  refine ⟨h, (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ ?_⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, coeff_sub, coeff_map,
    map_sub]
  have := congrArg (coeff · i) hh
  simp only [coeff_map] at this
  rw [← this, eq_intCast, eq_intCast, map_intCast, sub_self]

/-- In a finite extension `F` of `ℚ_p`, every element is a root of a polynomial over `ℤ_p`
whose derivative does not vanish there. -/
theorem exists_padicInt_polynomial {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra ℚ_[p] F]
    [FiniteDimensional ℚ_[p] F] (θ : F) :
    ∃ g : ℤ_[p][X], g.eval₂ ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) θ = 0 ∧
      g.derivative.eval₂ ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) θ ≠ 0 := by
  have hint : IsIntegral ℚ_[p] θ := Algebra.IsIntegral.isIntegral θ
  have hsep : (minpoly ℚ_[p] θ).Separable := (minpoly.irreducible hint).separable
  obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors ℤ_[p]) (minpoly ℚ_[p] θ)
  have hb0 : algebraMap ℤ_[p] ℚ_[p] b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).2 (nonZeroDivisors.ne_zero hb)
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ_[p]) (minpoly ℚ_[p] θ), ?_, ?_⟩
  · rw [← eval₂_map, hg, ← IsScalarTower.algebraMap_smul ℚ_[p] b, eval₂_smul, ← aeval_def,
      minpoly.aeval, mul_zero]
  · rw [← eval₂_map, ← derivative_map, hg, ← IsScalarTower.algebraMap_smul ℚ_[p] b,
      derivative_smul, eval₂_smul, ← aeval_def]
    exact mul_ne_zero ((_root_.map_ne_zero _).2 hb0)
      (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _))

/-- Let `W` be a henselian valuation ring of a field of characteristic `0` such that `W / pW` has
`p ^ d` elements, `d > 0`. Then the elements of `W` that are algebraic over `ℚ` are dense modulo
every power of `p`. -/
theorem exists_isAlgebraic_pow_dvd_sub {p d : ℕ} [Fact p.Prime] {L : Type u} [Field L] [CharZero L]
    (W : ValuationSubring L) [HenselianLocalRing W] (hd : 0 < d)
    (hW : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ d) (z : W) (n : ℕ) :
    ∃ x : W, (∃ h : ℤ[X], h ≠ 0 ∧ aeval x h = 0) ∧ (p : W) ^ n ∣ x - z := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨F, _, _, _, -, U, φ, hU, hdvd, -⟩ := exists_padicCompletion W hd hW
  obtain ⟨-, hWu⟩ := finite_and_not_isUnit_of_natCard_eq hp hd hW
  obtain ⟨_, hUu⟩ := finite_and_not_isUnit_of_natCard_eq hp hd hU
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] F).injective
  -- `U` contains `ℤ_p`
  have hR := not_isUnit_natCast_comap (algebraMap ℚ_[p] F) U p hUu
  have : Finite ((U.comap (algebraMap ℚ_[p] F)) ⧸
      Ideal.span {(p : U.comap (algebraMap ℚ_[p] F))}) :=
    finite_quotient_comap _ U p (by exact_mod_cast hp.ne_zero)
  let ψ : ℤ_[p] →+* U := ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict U
    fun x ↦ coe_mem_of_finite_quotient _ hR x
  obtain ⟨g, hg0, hg1⟩ := exists_padicInt_polynomial (p := p) (φ z : F)
  have hψ (q : ℤ_[p][X]) : ((q.eval₂ ψ (φ z) : U) : F) =
      q.eval₂ ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) (φ z : F) := by
    rw [← U.subtype_apply, hom_eval₂]
    rfl
  have hg0' : g.eval₂ ψ (φ z) = 0 := Subtype.ext ((hψ g).trans hg0)
  have hg1' : g.derivative.eval₂ ψ (φ z) ≠ 0 := fun h ↦ hg1 (by rw [← hψ, h]; rfl)
  -- `g'(θ)` divides some `p ^ r`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, g.derivative.eval₂ ψ (φ z) ∣ (p : U) ^ r := by
    let : Algebra ℤ_[p] U := ψ.toAlgebra
    set x := g.derivative.eval₂ ψ (φ z)
    obtain ⟨q, hq0, hq1⟩ := exists_padicInt_polynomial (p := p) (x : F)
    have halg : IsAlgebraic ℤ_[p] x := by
      refine ⟨q, fun h ↦ hq1 (by simp [h]), Subtype.ext ?_⟩
      rw [aeval_def, ← U.subtype_apply, hom_eval₂]
      exact hq0
    obtain ⟨c, hc0, hc⟩ := halg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg1')
    refine ⟨c.valuation, hc.trans ?_⟩
    nth_rw 1 [PadicInt.unitCoeff_spec hc0]
    rw [map_mul, map_pow, map_natCast]
    exact ((PadicInt.unitCoeff hc0).isUnit.map _).mul_left_dvd.2 dvd_rfl
  have hpU : (p : U) ≠ 0 := fun h ↦ hp.ne_zero (by exact_mod_cast congrArg Subtype.val h)
  -- the approximation `h`
  set N := 2 * (r + 1) + n + 1
  obtain ⟨h, k, hk⟩ := exists_int_polynomial_pow_dvd_sub g N
  have hφh (q : ℤ[X]) : φ (aeval z q) = (q.map (Int.castRingHom ℤ_[p])).eval₂ ψ (φ z) := by
    rw [aeval_def, hom_eval₂, eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hh0 : (p : W) ^ N ∣ aeval z h := by
    rw [← hdvd, hφh, sub_eq_iff_eq_add.1 hk, eval₂_add, hg0', add_zero, eval₂_mul, eval₂_C,
      map_pow, map_natCast]
    exact dvd_mul_right _ _
  have hh1 : ¬ (p : W) ^ (r + 1) ∣ aeval z (derivative h) := by
    intro hc
    rw [← hdvd, hφh, ← derivative_map, sub_eq_iff_eq_add.1 hk, derivative_add, eval₂_add,
      derivative_C_mul, eval₂_mul, eval₂_C, map_pow, map_natCast] at hc
    have h1 := (dvd_add_right (((pow_dvd_pow (p : U) (show r + 1 ≤ N by omega)).mul_right _))).1 hc
    have h2 := h1.trans hr
    rw [pow_succ, ← mul_one ((p : U) ^ r), mul_assoc, one_mul,
      mul_dvd_mul_iff_left (pow_ne_zero r hpU)] at h2
    exact hUu (isUnit_of_dvd_one h2)
  obtain ⟨c, hc⟩ := (ValuationRing.dvd_total (aeval z (derivative h))
    ((p : W) ^ (r + 1))).resolve_right hh1
  obtain ⟨e, he⟩ := hh0
  have hpm : (p : W) ∈ maximalIdeal W := hWu
  obtain ⟨x, hx, hxz⟩ := exists_isRoot_of_eval_eq_derivative_sq_mul (h.map (Int.castRingHom W))
    (a := z) (m := p ^ (n + 1) * (c ^ 2 * e))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hpm _ n.succ_pos)) (by
      rw [derivative_map, eval_map, eval_map]
      change aeval z h = aeval z (derivative h) ^ 2 * _
      calc aeval z h = ((p : W) ^ (r + 1)) ^ 2 * p ^ (n + 1) * e := by rw [he]; ring
        _ = _ := by rw [hc]; ring)
  refine ⟨x, ⟨h, ?_, ?_⟩, ?_⟩
  · rintro rfl
    exact hh1 (by simp)
  · rwa [IsRoot, eval_map] at hx
  · refine dvd_trans ?_ hxz
    rw [pow_succ]
    exact ⟨eval z (derivative (h.map (Int.castRingHom W))) * (p * (c ^ 2 * e)), by ring⟩

section Descent

variable {p d : ℕ} [Fact p.Prime] {K L : Type u} [Field K] [Field L] [Algebra K L]
  {W : ValuationSubring L}

/-- If `K` is algebraically closed in the henselian field `L` with a p-valuation `W`, then
`W = V + pⁿ W` for `V = W ∩ K`. -/
theorem exists_pow_dvd_sub_of_forall_isAlgebraic [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hK : ∀ x : L, IsAlgebraic K x → ∃ y, algebraMap K L y = x) (z : W) (n : ℕ) :
    ∃ x : W.comap (algebraMap K L),
      (p : W) ^ n ∣ z - valuationSubringComapHom (algebraMap K L) W x := by
  have := hW.charZero
  obtain ⟨x, ⟨h, h0, hx⟩, hxz⟩ := exists_isAlgebraic_pow_dvd_sub W hW.pos hW.card_quotient z n
  obtain ⟨y, hy⟩ := hK x (by
    refine ⟨h.map (Int.castRingHom K), ?_, ?_⟩
    · have : CharZero K := (algebraMap K L).charZero_iff (algebraMap K L).injective |>.2 this
      exact (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h0
    · have := congrArg W.subtype hx
      rw [aeval_def, hom_eval₂, map_zero] at this
      rw [aeval_def, eval₂_map, ← this]
      congr 1
      exact RingHom.ext_int _ _)
  refine ⟨⟨y, by rw [ValuationSubring.mem_comap, hy]; exact x.2⟩, ?_⟩
  rw [← dvd_neg, neg_sub]
  convert hxz
  exact Subtype.ext hy

/-- The p-rank descends to an algebraically closed subfield. -/
theorem isPValuation_comap_of_forall_isAlgebraic [HenselianLocalRing W] (hW : IsPValuation p d W)
    (hK : ∀ x : L, IsAlgebraic K x → ∃ y, algebraMap K L y = x) :
    IsPValuation p d (W.comap (algebraMap K L)) := by
  have := hW.charZero
  have hK0 : CharZero K := (algebraMap K L).charZero_iff (algebraMap K L).injective |>.2 this
  refine ⟨hK0, hW.pos, ?_⟩
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [← hW.card_quotient]
  refine Nat.card_eq_of_bijective _ ⟨injective_quotientMap_comap (algebraMap K L) W p hp0,
    fun z ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := exists_pow_dvd_sub_of_forall_isAlgebraic hW hK z 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simpa using hx

omit [Fact p.Prime] in
/-- An algebraically closed subfield of a henselian field is henselian. -/
theorem henselianLocalRing_comap_of_forall_isAlgebraic [HenselianLocalRing W]
    (hK : ∀ x : L, IsAlgebraic K x → ∃ y, algebraMap K L y = x) :
    HenselianLocalRing (W.comap (algebraMap K L)) where
  is_henselian := by
    intro f hf a ha hu
    let φ := valuationSubringComapHom (algebraMap K L) W
    have hφ : Function.Injective φ := fun x y h ↦
      Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
    have hloc : IsLocalHom φ := ⟨fun x hx ↦ by
      obtain ⟨y, hy⟩ := hx.exists_right_inv
      have hy' : algebraMap K L x * y = 1 := congrArg Subtype.val hy
      have hx0 : (x : K) ≠ 0 := by
        rintro h0
        rw [h0, map_zero, zero_mul] at hy'
        exact zero_ne_one hy'
      have hxi : (x : K)⁻¹ ∈ W.comap (algebraMap K L) := by
        rw [ValuationSubring.mem_comap, map_inv₀, inv_eq_of_mul_eq_one_right hy']
        exact y.2
      exact IsUnit.of_mul_eq_one ⟨_, hxi⟩ (Subtype.ext (mul_inv_cancel₀ hx0))⟩
    obtain ⟨β, hβ, hβa⟩ := HenselianLocalRing.is_henselian (f.map φ) (hf.map _) (φ a)
      (by rw [eval_map_apply]; exact (map_mem_nonunits_iff φ _).2 ha)
      (by rw [derivative_map, eval_map_apply]; exact hu.map _)
    obtain ⟨b, hb⟩ := hK β (by
      refine ⟨f.map (algebraMap _ K), ((hf.map _).ne_zero), ?_⟩
      have h := congrArg W.subtype (show (f.map φ).eval β = 0 from hβ)
      rw [eval_map, hom_eval₂, map_zero] at h
      rw [aeval_def, eval₂_map]
      exact h)
    have hbV : b ∈ W.comap (algebraMap K L) := by
      rw [ValuationSubring.mem_comap, hb]
      exact β.2
    have hbβ : φ ⟨b, hbV⟩ = β := Subtype.ext hb
    refine ⟨⟨b, hbV⟩, hφ ?_, ?_⟩
    · rw [map_zero, ← eval_map_apply, hbβ]
      exact hβ
    · rw [← hbβ, ← map_sub] at hβa
      exact (map_mem_nonunits_iff φ _).1 hβa

/-- In a henselian valuation ring with `p` in the maximal ideal, an element congruent to `1` modulo
`p ^ 3` is an `ℓ`-th power for every prime `ℓ`. -/
theorem exists_pow_eq_one_add [HenselianLocalRing W] (hpW : ¬ IsUnit (p : W)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (t : W) : ∃ w : W, w ^ ℓ = 1 + p ^ 3 * t := by
  have hp := (Fact.out : p.Prime)
  -- `ℓ` divides `p` in `W`
  obtain ⟨c, hc⟩ : (ℓ : W) ∣ p := by
    rcases eq_or_ne ℓ p with rfl | hne
    · exact dvd_rfl
    · obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hℓ hp).2 hne)
      have h : (a : W) * ℓ + b * p = 1 := by exact_mod_cast congrArg (Int.cast (R := W)) hab
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one h with h | h
      · exact (isUnit_of_mul_isUnit_right h).dvd
      · exact absurd (isUnit_of_mul_isUnit_right h) hpW
  obtain ⟨w, hw, -⟩ := exists_isRoot_of_eval_eq_derivative_sq_mul
    (X ^ ℓ - C (1 + (p : W) ^ 3 * t)) (a := 1) (m := p * -(c ^ 2 * t))
    (Ideal.mul_mem_right _ _ hpW) (by
      simp only [eval_sub, eval_pow, eval_X, eval_C, derivative_sub, derivative_X_pow,
        derivative_C, eval_mul, one_pow, sub_zero, mul_one]
      calc (1 : W) - (1 + p ^ 3 * t) = -(p ^ 2 * p * t) := by ring
        _ = _ := by nth_rw 1 [hc]; ring)
  exact ⟨w, by simpa [IsRoot, sub_eq_zero] using hw⟩

/-- The value group of an algebraically closed subfield of a p-adically closed field is a
`ℤ`-group. -/
theorem isPresburgerGroup_comap_of_forall_isAlgebraic [HenselianLocalRing W]
    (hW : IsPValuation p d W) (hZ : IsPresburgerGroup W.ValueGroupˣ)
    (hK : ∀ x : L, IsAlgebraic K x → ∃ y, algebraMap K L y = x) :
    IsPresburgerGroup (W.comap (algebraMap K L)).ValueGroupˣ := by
  set V := W.comap (algebraMap K L) with hV
  have hp := (Fact.out : p.Prime)
  have hW0 := hW.charZero
  have hpv : W.valuation (p : L) < 1 := hW.valuation_natCast_lt_one hp
  have hpv0 : 0 < W.valuation (p : L) :=
    (Valuation.pos_iff _).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpW := (finite_and_not_isUnit_of_natCard_eq hp hW.pos hW.card_quotient).2
  obtain ⟨ϖ, h1, hmin, hdiv⟩ := hZ
  -- a uniformizer in `K`
  obtain ⟨π, hπ⟩ : ∃ π : K, W.valuation (algebraMap K L π) = ((ϖ⁻¹ : W.ValueGroupˣ) : _) := by
    obtain ⟨b, hb⟩ := W.valuation_surjective ((ϖ⁻¹ : W.ValueGroupˣ) : W.ValueGroup)
    have hb1 : W.valuation b < 1 := by
      rw [hb]; exact_mod_cast inv_lt_one'.2 h1
    have hpb : W.valuation (p : L) ≤ W.valuation b := by
      have h2 := hmin (Units.mk0 _ hpv0.ne')⁻¹ (one_lt_inv'.2 (by exact_mod_cast hpv))
      rw [hb]
      exact_mod_cast (le_inv' (a := Units.mk0 _ hpv0.ne') (b := ϖ)).2 h2
    obtain ⟨c, e, he⟩ := exists_pow_dvd_sub_of_forall_isAlgebraic hW hK
      ⟨b, (W.valuation_le_one_iff b).1 hb1.le⟩ 2
    refine ⟨c, ?_⟩
    have he' : b - algebraMap K L c = (p : L) ^ 2 * e := congrArg Subtype.val he
    rw [← hb]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap, he', map_mul, map_pow]
    refine ((mul_le_of_le_one_right' (W.valuation_le_one e)).trans_lt ?_).trans_le hpb
    rw [pow_two]
    exact mul_lt_of_lt_one_left hpv0 hpv
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hπ
    exact (Units.ne_zero _) hπ.symm
  have hle := valuation_algebraMap_le_iff (V := V) (W := W) (K := K) (L := L) rfl
  have hvπ : V.valuation π ≠ 0 := (_root_.map_ne_zero _).2 hπ0
  refine isPresburgerGroup_of_forall_prime (ϖ := (Units.mk0 _ hvπ)⁻¹) ?_ (fun γ hγ ↦ ?_)
    fun ℓ hℓ γ ↦ ?_
  · rw [one_lt_inv', ← Units.val_lt_val]
    have := (valuation_algebraMap_lt_iff (V := V) (W := W) rfl π 1).1 (by
      rw [map_one, map_one, hπ]; exact_mod_cast inv_lt_one'.2 h1)
    simpa using this
  · obtain ⟨a, ha⟩ := V.valuation_surjective γ
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← ha, map_zero])
    have hva : W.valuation (algebraMap K L a) ≠ 0 := by simpa using ha0
    have h2 := (valuation_algebraMap_lt_iff (V := V) (W := W) rfl 1 a).2 (by
      rw [map_one, ha]; exact_mod_cast hγ)
    rw [map_one, map_one] at h2
    have h3 := hmin (Units.mk0 _ hva) (by exact_mod_cast h2)
    rw [inv_le_iff_one_le_mul, ← Units.val_le_val]
    have h4 := (hle 1 (a * π)).1 (by
      rw [map_one, map_one, map_mul, map_mul, hπ]
      exact_mod_cast (le_mul_inv_iff_mul_le (a := Units.mk0 _ hva) (b := ϖ)).2
        ((one_mul ϖ).trans_le h3))
    rw [map_one, map_mul, ha] at h4
    simpa using h4
  · obtain ⟨a, ha⟩ := V.valuation_surjective γ
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (by rw [← ha, map_zero])
    have hva : W.valuation (algebraMap K L a) ≠ 0 := by simpa using ha0
    obtain ⟨k, -, δ, hδ⟩ := hdiv ℓ hℓ.pos (Units.mk0 _ hva)
    replace hδ : W.valuation (algebraMap K L a) = (ϖ : W.ValueGroup) ^ k * (δ : W.ValueGroup) ^ ℓ :=
      by simpa using congrArg Units.val hδ
    obtain ⟨b, hb⟩ := W.valuation_surjective δ
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact δ.ne_zero (by rw [← hb, map_zero])
    set u := algebraMap K L (a * π ^ k) / b ^ ℓ with hu
    have hvu : W.valuation u = 1 := by
      rw [hu, map_div₀, map_mul, map_pow, map_mul, map_pow, map_pow, hπ, hδ, hb]
      have h2 := δ.ne_zero
      have h3 := ϖ.ne_zero
      rw [Units.val_inv_eq_inv_val, inv_pow]
      field_simp
    -- approximate the unit `u` by a unit `u₀` of `V`
    obtain ⟨u₀, e, he⟩ := exists_pow_dvd_sub_of_forall_isAlgebraic hW hK
      ⟨u, (W.valuation_le_one_iff u).1 hvu.le⟩ 3
    replace he : u - algebraMap K L u₀ = (p : L) ^ 3 * e := congrArg Subtype.val he
    have hvu₀ : W.valuation (algebraMap K L u₀) = 1 := by
      rw [← hvu]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, he, map_mul, map_pow, hvu]
      exact (mul_le_of_le_one_right' (W.valuation_le_one e)).trans_lt
        (pow_lt_one₀ zero_le hpv (by norm_num))
    have hu₀ : algebraMap K L u₀ ≠ 0 := fun h ↦ by
      rw [h, map_zero] at hvu₀
      exact zero_ne_one hvu₀
    -- `u / u₀` is an `ℓ`-th power
    obtain ⟨w, hw⟩ := exists_pow_eq_one_add (p := p) hpW hℓ
      ⟨e / algebraMap K L u₀, (W.valuation_le_one_iff _).1 (by
        rw [map_div₀, hvu₀, div_one]; exact W.valuation_le_one e)⟩
    replace hw : (w : L) ^ ℓ = 1 + (p : L) ^ 3 * (e / algebraMap K L u₀) :=
      congrArg Subtype.val hw
    have hwu : algebraMap K L u₀ * (w : L) ^ ℓ = u := by
      rw [hw, mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hu₀, ← he]
      ring
    have hpow : ((w : L) * b) ^ ℓ = algebraMap K L (a * π ^ k / u₀) := by
      rw [map_div₀, eq_div_iff hu₀, mul_pow]
      calc (w : L) ^ ℓ * b ^ ℓ * algebraMap K L u₀ = u * b ^ ℓ := by rw [← hwu]; ring
        _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ hb0)
    obtain ⟨y, hy⟩ := hK (w * b) (IsAlgebraic.of_pow hℓ.pos (hpow ▸ isAlgebraic_algebraMap _))
    have hy' : y ^ ℓ = a * π ^ k / u₀ := (algebraMap K L).injective (by rw [map_pow, hy, hpow])
    have hu₀' : (u₀ : K) ≠ 0 := fun h ↦ hu₀ (by rw [h, map_zero])
    have hay : a * π ^ k = u₀ * y ^ ℓ := by rw [hy']; field_simp
    have hvu₀' : V.valuation u₀ = 1 := by
      have := (valuation_algebraMap_eq_iff (V := V) (W := W) rfl u₀ 1).1
        (by rw [hvu₀, map_one, map_one])
      rwa [map_one] at this
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hℓ.ne_zero, mul_zero] at hay
      exact mul_ne_zero ha0 (pow_ne_zero _ hπ0) hay
    have hvay := congrArg V.valuation hay
    rw [map_mul, map_mul, map_pow, map_pow, hvu₀', one_mul, ha] at hvay
    refine ⟨k, Units.mk0 (V.valuation y) ((_root_.map_ne_zero _).2 hy0), Units.ext ?_⟩
    rw [zpow_natCast, inv_pow, eq_comm, inv_mul_eq_iff_eq_mul.2]
    exact Units.ext (by simpa [mul_comm] using hvay.symm)

end Descent

/-- **Prestel–Roquette, Thm. 3.4.** Let `W` be a p-adically closed valuation ring of `L` of p-rank
`d`, and `K ⊆ L` a subfield containing all elements of `L` that are algebraic over `K`. Then
`W ∩ K` is p-adically closed of p-rank `d`. -/
theorem isPadicallyClosed_comap_of_forall_isAlgebraic (p : ℕ) [Fact p.Prime] {d : ℕ}
    {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}
    (hW : IsPadicallyClosed p d W) (hK : ∀ x : L, IsAlgebraic K x → ∃ y, algebraMap K L y = x) :
    IsPadicallyClosed p d (W.comap (algebraMap K L)) := by
  obtain ⟨_, hZ⟩ := (isPadicallyClosed_iff p hW.1).1 hW
  exact (isPadicallyClosed_iff p (isPValuation_comap_of_forall_isAlgebraic hW.1 hK)).2
    ⟨henselianLocalRing_comap_of_forall_isAlgebraic hK,
      isPresburgerGroup_comap_of_forall_isAlgebraic hW.1 hZ hK⟩

end SectionConjecture.Standard
