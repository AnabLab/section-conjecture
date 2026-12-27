import OAI.RingTheory.LogValuation.Extension
import Mathlib.RingTheory.Smooth.IntegralClosure
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.PartI.HenselLift
import SectionConjecture.Standard.PadicRankExtension

/-!
# p-adically closed fields are henselian

The henselian part of "only if" in Prestel–Roquette, *Formally p-adic fields*, LNM 1050,
Thm. 3.1, p. 34. There it follows from the fact that the henselization is an immediate algebraic
extension. We prove directly what is needed. Let `f ∈ V[X]` be monic with a simple root `a`
modulo `𝔪_V`, let `W` be an extension of `V` to the algebraic closure, and let `α` be the root
of `f` with `α ≡ a` modulo `𝔪_W`. Then `K(α)` has the same p-rank as `K`
(`isDenseMod_of_simple_root`):

* Newton's iteration gives `c ∈ V` with `α ≡ c` modulo `p`, because `f(a) ^ k ∈ p V` for some `k`
  (`exists_pow_dvd_sub`);
* for `y` integral over `V` and `g` the minimal polynomial of `α`, `g'(α) y = q(α)` with
  `q ∈ V[X]`, and `g'(α)` is a unit of `W`, so `y ≡ q(c) / g'(c)` modulo `p`;
* every element of `W ∩ K(α)` is `b / s` with `b`, `s` integral over `V` and `s` a unit of `W`.
-/

open IsLocalRing Polynomial

namespace SectionConjecture.Standard

open FundamentalInequality

/-- Newton's iteration `c ↦ c - f(c) / f'(a)` towards a root `α` of `f` in an extension ring. -/
theorem exists_pow_dvd_sub {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X])
    {α : S} (hα : (f.map φ).eval α = 0) {a : R} (hu : IsUnit (f.derivative.eval a))
    (h0 : φ (f.eval a) ∣ α - φ a) (n : ℕ) : ∃ c : R, φ (f.eval a) ^ (n + 1) ∣ α - φ c := by
  induction n with
  | zero => exact ⟨a, by simpa using h0⟩
  | succ n ih =>
    obtain ⟨c, e, he⟩ := ih
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨r, hr⟩ := h0
    obtain ⟨q, hq⟩ := sub_dvd_eval_sub α (φ a) (f.map φ).derivative
    obtain ⟨k, hk⟩ := (f.map φ).binomExpansion α (φ c - α)
    have hv' : (f.map φ).derivative.eval (φ a) * φ v = 1 := by
      rw [derivative_map, eval_map_apply, ← map_mul, hv, map_one]
    rw [add_sub_cancel, hα, zero_add, eval_map_apply] at hk
    set t := φ (f.eval a)
    refine ⟨c - v * f.eval c, φ v * (-(e * r * q) + k * t ^ n * e ^ 2), ?_⟩
    rw [map_sub, map_mul, hk]
    set D := (f.map φ).derivative.eval α
    set D' := (f.map φ).derivative.eval (φ a)
    have hC : φ c = α - t ^ (n + 1) * e := by rw [← he]; ring
    have hD : D = D' + t * r * q := by rw [← hr, ← hq]; ring
    rw [hC, hD]
    linear_combination (-(t ^ (n + 1) * e)) * hv'

/-- Dividing congruences: if `u y = q` with `u` a unit, and `u`, `q` are congruent modulo a
nonunit `n` to images under the local map `φ`, then so is `y`. -/
theorem exists_dvd_sub_of_mul_eq {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]
    (φ : R →+* S) [IsLocalHom φ] {n : S} (hn : ¬ IsUnit n) {u y q : S} (hu : IsUnit u)
    (h : u * y = q) {u₀ q₀ : R} (hu₀ : n ∣ u - φ u₀) (hq₀ : n ∣ q - φ q₀) :
    ∃ b : R, n ∣ y - φ b := by
  have hu₀' : IsUnit u₀ := by
    refine isUnit_of_map_unit φ _ (by_contra fun hc ↦ ?_)
    have h1 : u - φ u₀ ∈ maximalIdeal S := Ideal.mem_of_dvd _ hu₀ hn
    exact (by simpa using add_mem h1 (show φ u₀ ∈ maximalIdeal S from hc) :
      u ∈ maximalIdeal S) hu
  obtain ⟨v, hv⟩ := hu₀'.exists_right_inv
  obtain ⟨r, hr⟩ := hu₀
  obtain ⟨t, ht⟩ := hq₀
  have hv' : φ u₀ * φ v = 1 := by rw [← map_mul, hv, map_one]
  refine ⟨v * q₀, φ v * (t - r * y), ?_⟩
  rw [map_mul]
  linear_combination (-y) * hv' - φ v * y * hr + φ v * ht + φ v * h

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : ValuationSubring K} {W : ValuationSubring L}

/-- Let `L = K(α)` with `α` a root of a monic `f ∈ V[X]` that is congruent modulo `𝔪_W` to a
simple root `a ∈ V` of `f` modulo `𝔪_V`. If powers of `𝔪_V` are divisible by `n`, then
`W = V + n W`. -/
theorem isDenseMod_of_simple_root [Algebra.IsAlgebraic K L] (hVW : W.comap (algebraMap K L) = V)
    {n : ℕ} (hn : ¬ IsUnit (n : V)) (hnil : ∃ k : ℕ, ∀ x ∈ maximalIdeal V, (n : V) ∣ x ^ k)
    {f : V[X]} (hf : f.Monic) {α : W} (hα : (f.map (toMap hVW)).eval α = 0)
    (hgen : Function.Surjective (aeval (R := K) (α : L)))
    {a : V} (hu : IsUnit (f.derivative.eval a)) (haα : α - toMap hVW a ∈ maximalIdeal W) :
    IsDenseMod n V W := by
  have := isLocalHom_toMap hVW
  set φ := toMap hVW
  have hnW : ¬ IsUnit (n : W) := fun h ↦ hn (isUnit_of_map_unit φ _ (by rwa [map_natCast]))
  have hnW' : (n : W) ∈ maximalIdeal W := hnW
  have hφL (P : V[X]) : (((P.map φ).eval α : W) : L) = aeval (α : L) P := by
    rw [← W.subtype_apply, eval_map, hom_eval₂, aeval_def]
    rfl
  -- Newton's iteration
  obtain ⟨c, hc⟩ : ∃ c : V, (n : W) ∣ α - φ c := by
    obtain ⟨m, hm⟩ := (f.map φ).binomExpansion (φ a) (α - φ a)
    rw [add_sub_cancel, hα, derivative_map, eval_map_apply, eval_map_apply] at hm
    have hunit : IsUnit (φ (f.derivative.eval a) + m * (α - φ a)) := by
      by_contra hc
      have := sub_mem (show _ ∈ maximalIdeal W from hc) (Ideal.mul_mem_left _ m haα)
      rw [add_sub_cancel_right] at this
      exact this (hu.map φ)
    obtain ⟨u, hu1⟩ := hunit.exists_right_inv
    have hdvd : φ (f.eval a) ∣ α - φ a :=
      ⟨-u, by linear_combination (-(α - φ a)) * hu1 - u * hm⟩
    have ht : f.eval a ∈ maximalIdeal V := by
      intro h
      have h1 : φ (f.eval a) ∈ maximalIdeal W := by
        rw [show φ (f.eval a) = -(φ (f.derivative.eval a) + m * (α - φ a)) * (α - φ a) by
          linear_combination -hm]
        exact Ideal.mul_mem_left _ _ haα
      exact h1 (h.map φ)
    obtain ⟨k, hk⟩ := hnil
    obtain ⟨c, hc⟩ := exists_pow_dvd_sub φ f hα hu hdvd k
    refine ⟨c, dvd_trans ?_ hc⟩
    rw [pow_succ]
    simpa using ((map_dvd φ (hk _ ht)).mul_right _ : _ ∣ φ (f.eval a ^ k) * φ (f.eval a))
  have hcP (P : V[X]) : (n : W) ∣ (P.map φ).eval α - φ (P.eval c) := by
    rw [← eval_map_apply]
    exact hc.trans (sub_dvd_eval_sub _ _ _)
  -- the minimal polynomial `g` of `α`
  have hαint : IsIntegral V (α : L) := ⟨f, hf, by
    rw [← aeval_def, ← hφL, hα]; rfl⟩
  set g := minpoly V (α : L)
  have hgK : minpoly K (α : L) = g.map (algebraMap V K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hαint
  have hgu : IsUnit ((g.derivative.map φ).eval α) := by
    obtain ⟨h, hh⟩ : g ∣ f := minpoly.isIntegrallyClosed_dvd hαint (by
      rw [← hφL, hα]; rfl)
    have hgα : (g.map φ).eval α = 0 := Subtype.ext (by rw [hφL, minpoly.aeval]; rfl)
    have h1 : (f.derivative.map φ).eval α =
        (g.derivative.map φ).eval α * (h.map φ).eval α := by
      rw [hh, derivative_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, eval_add,
        eval_mul, eval_mul, hgα, zero_mul, add_zero]
    refine isUnit_of_mul_isUnit_left (y := (h.map φ).eval α) (h1 ▸ ?_)
    by_contra hcon
    have h2 : (f.derivative.map φ).eval α - φ (f.derivative.eval a) ∈ maximalIdeal W := by
      rw [← eval_map_apply]
      exact Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ _) haα
    have h3 := sub_mem (show _ ∈ maximalIdeal W from hcon) h2
    rw [sub_sub_cancel] at h3
    exact h3 (hu.map φ)
  -- integral elements
  have hint (y : L) (hy : IsIntegral V y) (hyW : y ∈ W) :
      ∃ b : V, (n : W) ∣ (⟨y, hyW⟩ : W) - φ b := by
    obtain ⟨P, hP, hPint⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (R := V)
      (φ := (aeval (R := K) (α : L)).restrictScalars V) hgen
      (minpoly.monic (Algebra.IsIntegral.isIntegral (α : L)))
      (fun i ↦ by rw [hgK, coeff_map]; exact isIntegral_algebraMap)
      (minpoly.ker_aeval_eq_span_minpoly K (α : L)) hy
    obtain ⟨Q, rfl⟩ : P ∈ lifts (algebraMap V K) := (lifts_iff_coeff_lifts P).2 fun i ↦
      IsIntegrallyClosed.isIntegral_iff.1 (hPint i)
    refine exists_dvd_sub_of_mul_eq φ hnW hgu (q := (Q.map φ).eval α) (Subtype.ext ?_)
      (hcP _) (hcP _)
    change (((g.derivative.map φ).eval α : W) : L) * y = (((Q.map φ).eval α : W) : L)
    rw [hφL, hφL, ← aeval_map_algebraMap K, ← derivative_map, ← hgK,
      ← aeval_map_algebraMap K _ Q]
    exact hP
  intro z hz
  obtain ⟨s, b, hs, hb, hvs, hzs⟩ := exists_mul_eq hVW hz
  have hsW := mem_of_isIntegral hVW hs
  have hbW := mem_of_isIntegral hVW hb
  obtain ⟨s₀, hs₀⟩ := hint s hs hsW
  obtain ⟨b₀, hb₀⟩ := hint b hb hbW
  obtain ⟨c, y, hy⟩ := exists_dvd_sub_of_mul_eq φ hnW (u := ⟨s, hsW⟩) (y := ⟨z, hz⟩)
    ((W.valuation_eq_one_iff _).2 hvs) (Subtype.ext ((mul_comm s z).trans hzs)) hs₀ hb₀
  refine ⟨c, c.2, y, y.2, ?_⟩
  have h : z - algebraMap K L c = n * y := by simpa [φ] using congrArg Subtype.val hy
  rw [← h]
  ring

/-- **Prestel–Roquette, Thm. 3.1, "only if", first part.** A p-adically closed field is
henselian. -/
theorem IsPadicallyClosed.henselianLocalRing {p d : ℕ} (hp : p.Prime) {K : Type} [Field K]
    {V : ValuationSubring K} (hV : IsPadicallyClosed p d V) : HenselianLocalRing V where
  is_henselian := by
    intro f hf a ha hu
    let C := AlgebraicClosure K
    obtain ⟨U, hU⟩ :=
      OAI.RingTheory.LogValuation.exists_subring_extension V (algebraMap K C)
    have := isLocalHom_toMap hU
    have : HenselianLocalRing U := SectionConjecture.ValuationSubring.henselianLocalRing U
    obtain ⟨β, hβ, hβa⟩ := HenselianLocalRing.is_henselian (R := U) (f.map (toMap hU)) (hf.map _)
      (toMap hU a) (by rw [eval_map_apply]; exact map_mem_nonunits_iff _ _ |>.2 ha)
      (by rw [derivative_map, eval_map_apply]; exact hu.map _)
    let L := IntermediateField.adjoin K {(β : C)}
    let W := U.comap (algebraMap L C)
    have hVW : W.comap (algebraMap K L) = V := by
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, hU]
    let α₀ : L := ⟨β, IntermediateField.mem_adjoin_simple_self K _⟩
    let α : W := ⟨α₀, β.2⟩
    have hα : (f.map (toMap hVW)).eval α = 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      have h := congrArg Subtype.val (show (f.map (toMap hU)).eval β = 0 from hβ)
      rw [← U.subtype_apply, eval_map, hom_eval₂] at h
      change algebraMap L C (W.subtype _) = 0
      rw [eval_map, hom_eval₂, hom_eval₂]
      exact h
    have hfin := finite_and_not_isUnit_of_natCard_eq hp hV.1.pos hV.1.card_quotient
    have := hfin.1
    obtain ⟨k, hk⟩ := exists_pow_mem_span V (p : V)
    have hd : IsDenseMod p V W := by
      refine isDenseMod_of_simple_root hVW hfin.2
        ⟨k, fun x hx ↦ Ideal.mem_span_singleton.1 (hk x hx)⟩ hf hα ?_ hu ?_
      · exact surjective_aeval_adjoin_simple _ (Algebra.IsAlgebraic.isAlgebraic _)
      · rw [ValuationSubring.valuation_lt_one_iff] at hβa ⊢
        exact (valuation_algebraMap_lt_iff (V := W) (W := U) rfl _ 1).1 (by simpa using hβa)
    obtain ⟨b, hb⟩ := hV.2 L W hVW ((isPValuation_iff_isDenseMod hp hV.1 hVW).2 hd) α₀
    have hbβ : algebraMap K C b = β := congrArg (algebraMap L C) hb
    have hbV : b ∈ V := by
      rw [← hU, ValuationSubring.mem_comap, hbβ]
      exact β.2
    have hbβ' : toMap hU ⟨b, hbV⟩ = β := Subtype.ext hbβ
    refine ⟨⟨b, hbV⟩, ?_, ?_⟩
    · have hinj : Function.Injective (toMap hU) := fun x y hxy ↦
        Subtype.ext ((algebraMap K C).injective (congrArg Subtype.val hxy))
      refine hinj ?_
      rw [map_zero, ← eval_map_apply, hbβ']
      exact hβ
    · rw [← hbβ', ← map_sub] at hβa
      exact fun h ↦ hβa (h.map _)

end SectionConjecture.Standard
