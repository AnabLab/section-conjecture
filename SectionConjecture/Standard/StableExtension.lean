import Mathlib.Algebra.Polynomial.Identities
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.Transcendence.Deep.Et.Integral
import OAI.RingTheory.LogValuation.Extension
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Standard.PadicRankExtension

/-!
# Coarsenings of Henselian valuation rings

Let `W` be a valuation ring of `L` and `ϖ ∈ W` a nonzero element of value `< 1`. We study the
coarsening `coarse W ϖ = W[1/ϖ]`, whose maximal ideal is `⋂ ϖ ^ n W`.

A valuation ring `V` of a field `L` of characteristic zero has a *stable extension* if some
valuation ring of the algebraic closure lies over `V` and is stable under the Galois group. This
holds for the coarsenings of a Henselian valuation ring (`hasStableExtension_coarse`), and implies
Hensel's lemma (`HasStableExtension.exists_root`).
-/

namespace SectionConjecture.Standard

open Polynomial

variable {L : Type*} [Field L]

/-- The valuation ring `W[1/ϖ]`. -/
def coarse (W : ValuationSubring L) (ϖ : L) (hϖ : ϖ ∈ W) : ValuationSubring L where
  carrier := {x | ∃ n : ℕ, ϖ ^ n * x ∈ W}
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [show ϖ ^ (n + m) * (x * y) = ϖ ^ n * x * (ϖ ^ m * y) by ring]
                     exact mul_mem hn hm⟩
  one_mem' := ⟨0, by simp [one_mem]⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show ϖ ^ (n + m) * (x + y) = ϖ ^ m * (ϖ ^ n * x) + ϖ ^ n * (ϖ ^ m * y) by ring]
    exact add_mem (mul_mem (pow_mem hϖ _) hn) (mul_mem (pow_mem hϖ _) hm)
  zero_mem' := ⟨0, by simp [zero_mem]⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact neg_mem hn⟩
  mem_or_inv_mem' x := (W.mem_or_inv_mem x).imp (fun h ↦ ⟨0, by simpa using h⟩)
    fun h ↦ ⟨0, by simpa using h⟩

section coarse

variable {W : ValuationSubring L} {ϖ : L} (hϖ : ϖ ∈ W)

theorem mem_coarse {x : L} : x ∈ coarse W ϖ hϖ ↔ ∃ n : ℕ, ϖ ^ n * x ∈ W := Iff.rfl

theorem le_coarse : W ≤ coarse W ϖ hϖ := fun x hx ↦ ⟨0, by simpa using hx⟩

/-- The maximal ideal of `W[1/ϖ]` is `⋂ ϖ ^ n W`. -/
theorem valuation_coarse_lt_one_iff (h0 : ϖ ≠ 0) (h1 : W.valuation ϖ < 1) {x : L} :
    (coarse W ϖ hϖ).valuation x < 1 ↔ ∀ n : ℕ, x / ϖ ^ n ∈ W := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_mem]
  have hv : 0 < (coarse W ϖ hϖ).valuation x := (Valuation.pos_iff _).mpr hx
  have h2 : (coarse W ϖ hϖ).valuation x < 1 ↔ x⁻¹ ∉ coarse W ϖ hϖ := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv, not_le]
  rw [h2, mem_coarse, not_exists]
  constructor
  · intro h n
    refine (W.mem_or_inv_mem (x / ϖ ^ n)).resolve_right fun h' ↦ h n ?_
    rwa [inv_div, div_eq_mul_inv] at h'
  · intro h n hn
    have h3 := mul_mem (h (n + 1)) hn
    rw [show x / ϖ ^ (n + 1) * (ϖ ^ n * x⁻¹) = ϖ⁻¹ by
      field_simp; rw [pow_succ], ← W.valuation_le_one_iff,
      map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr h0)] at h3
    exact h3.not_gt h1

theorem valuation_coarse_self (h0 : ϖ ≠ 0) : (coarse W ϖ hϖ).valuation ϖ = 1 := by
  have h1 : ϖ ∈ coarse W ϖ hϖ := le_coarse hϖ hϖ
  have h2 : ϖ⁻¹ ∈ coarse W ϖ hϖ := ⟨1, by simp [h0, one_mem]⟩
  rw [← ValuationSubring.valuation_le_one_iff] at h1 h2
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr h0)] at h2
  exact le_antisymm h1 h2

end coarse

/-- If `p` is a non-unit of `W`, integers are units of `W[1/p]`. -/
theorem valuation_coarse_natCast [CharZero L] {W : ValuationSubring L} {p : ℕ} (hp : p.Prime)
    (h1 : W.valuation (p : L) < 1) (hpW : (p : L) ∈ W) {n : ℕ} (hn : n ≠ 0) :
    (coarse W (p : L) hpW).valuation (n : L) = 1 := by
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  push_cast
  rw [map_mul, map_pow, valuation_coarse_self hpW hp0, one_pow, one_mul]
  refine le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).mpr
    (natCast_mem _ m)) (not_lt.mp fun h ↦ ?_)
  rw [valuation_coarse_lt_one_iff hpW hp0 h1] at h
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)
  have h2 : (u : L) + v * (m / p ^ 1) = (p : L)⁻¹ := by
    have := congrArg (Int.cast : ℤ → L) huv
    push_cast at this
    field_simp
    linear_combination this
  have h3 := add_mem (intCast_mem W u) (mul_mem (intCast_mem W v) (h 1))
  rw [h2, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hp0)] at h3
  exact h3.not_gt h1

/-- A Henselian valuation ring has only one extension to an algebraic extension. -/
theorem eq_of_comap_eq_of_henselian {A : Type*} [Field A] [Algebra L A] [Algebra.IsAlgebraic L A]
    {V : ValuationSubring L} [HenselianLocalRing V] {W₁ W₂ : ValuationSubring A}
    (h₁ : W₁.comap (algebraMap L A) = V) (h₂ : W₂.comap (algebraMap L A) = V) : W₁ = W₂ := by
  have : IsLocalRing (integralClosure V A) :=
    OAI.NumberTheory.Transcendence.Hensel.local_of_domain V
  have h1 := IsLocalRing.eq_maximalIdeal (FundamentalInequality.isMaximal_closureIdeal (V := V) h₁)
  have h2 := IsLocalRing.eq_maximalIdeal (FundamentalInequality.isMaximal_closureIdeal (V := V) h₂)
  exact le_antisymm (FundamentalInequality.le_of_closureIdeal_eq h₁ h₂ (h1.trans h2.symm))
    (FundamentalInequality.le_of_closureIdeal_eq h₂ h₁ (h2.trans h1.symm))

/-- Some valuation ring of the algebraic closure lies over `V` and is stable under the Galois
group. -/
def HasStableExtension (V : ValuationSubring L) : Prop :=
  ∃ S : ValuationSubring (AlgebraicClosure L), S.comap (algebraMap L (AlgebraicClosure L)) = V ∧
    ∀ (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L), ∀ x ∈ S, σ x ∈ S

theorem hasStableExtension_coarse (W : ValuationSubring L) [HenselianLocalRing W] {ϖ : L}
    (hϖ : ϖ ∈ W) : HasStableExtension (coarse W ϖ hϖ) := by
  obtain ⟨S, hS⟩ := OAI.RingTheory.LogValuation.exists_subring_extension W
    (algebraMap L (AlgebraicClosure L))
  have hmem : ∀ x : L, algebraMap L (AlgebraicClosure L) x ∈ S ↔ x ∈ W := fun x ↦ by
    rw [← hS]; rfl
  refine ⟨coarse S (algebraMap L _ ϖ) ((hmem ϖ).mpr hϖ), ?_, fun σ x ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · ext x
    change (∃ n : ℕ, _) ↔ ∃ n : ℕ, _
    simp only [← map_pow, ← map_mul, hmem]
  · have h1 : S.comap (σ : AlgebraicClosure L →+* AlgebraicClosure L) = S := by
      refine eq_of_comap_eq_of_henselian (V := W) ?_ hS
      ext x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ← hmem]
      simp
    rw [← h1, ValuationSubring.mem_comap] at hn
    simpa using hn

namespace HasStableExtension

/-- An automorphism preserving a valuation ring preserves its maximal ideal. -/
theorem _root_.SectionConjecture.Standard.valuation_ringEquiv_apply_lt_one {A : Type*} [Field A]
    {S : ValuationSubring A} (σ : A ≃+* A) (h' : ∀ x ∈ S, σ.symm x ∈ S)
    {x : A} (hx : S.valuation x < 1) : S.valuation (σ x) < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  by_contra hlt
  have h1 : (σ x)⁻¹ ∈ S := S.mem_of_valuation_le_one _
    (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.mp hlt))
  have h2 := h' _ h1
  rw [map_inv₀, RingEquiv.symm_apply_apply, ← S.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)] at h2
  exact h2.not_gt hx

/-- **Hensel's lemma**: a simple root of the residue polynomial lifts. -/
theorem exists_root [CharZero L] {V : ValuationSubring L} (hV : HasStableExtension V) {f : L[X]}
    (hf : f.Monic) (hfV : ∀ n, f.coeff n ∈ V) {r : L} (hr : r ∈ V)
    (h0 : V.valuation (f.eval r) < 1) (h1 : V.valuation (f.derivative.eval r) = 1) :
    ∃ x : L, f.eval x = 0 ∧ V.valuation (x - r) < 1 := by
  classical
  obtain ⟨S, hS, hσ⟩ := hV
  let A := AlgebraicClosure L
  let i := algebraMap L A
  have hmem : ∀ x : L, i x ∈ S ↔ x ∈ V := fun x ↦ by rw [← hS]; rfl
  have hlt : ∀ x : L, S.valuation (i x) < 1 ↔ V.valuation x < 1 := fun x ↦ by
    simpa using valuation_algebraMap_lt_iff hS x 1
  have heq : ∀ x : L, S.valuation (i x) = 1 ↔ V.valuation x = 1 := fun x ↦ by
    simpa using valuation_algebraMap_eq_iff hS x 1
  -- the polynomial over `S`
  obtain ⟨F, hF⟩ : ∃ F : S[X], F.map S.subtype = f.map i := by
    have h : f.map i ∈ lifts S.subtype := by
      rw [lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hmem _).mpr (hfV n)⟩, by simp⟩
    exact (mem_lifts _).mp h
  have hFe : ∀ z : S, ((F.eval z : S) : A) = (f.map i).eval (z : A) := fun z ↦ by
    rw [← hF, eval_map]
    exact hom_eval₂ F (RingHom.id S) S.subtype z
  have hFe' : ∀ z : S, ((F.derivative.eval z : S) : A) = (f.map i).derivative.eval (z : A) :=
    fun z ↦ by
      rw [← hF, derivative_map, eval_map]
      exact hom_eval₂ F.derivative (RingHom.id S) S.subtype z
  have hir : i r ∈ S := (hmem r).mpr hr
  -- two roots congruent to `r` are equal
  have huniq : ∀ α β : A, (f.map i).eval α = 0 → (f.map i).eval β = 0 → S.valuation (α - i r) < 1 →
      S.valuation (β - i r) < 1 → β = α := by
    intro α β hα hβ hαr hβr
    have hmr : ∀ {α : A}, S.valuation (α - i r) < 1 → α ∈ S := fun {α} h ↦ by
      have := add_mem (S.mem_of_valuation_le_one _ h.le) hir
      rwa [sub_add_cancel] at this
    let a : S := ⟨α, hmr hαr⟩
    let b : S := ⟨β, hmr hβr⟩
    let ρ : S := ⟨i r, hir⟩
    have hmax : ∀ {z : S}, z ∈ IsLocalRing.maximalIdeal S ↔ S.valuation (z : A) < 1 :=
      fun {z} ↦ S.valuation_lt_one_iff z
    have ha : F.eval a = 0 := Subtype.ext ((hFe a).trans hα)
    have hb : F.eval b = 0 := Subtype.ext ((hFe b).trans hβ)
    by_contra hne
    have hba : b - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hne (congrArg Subtype.val h)
    obtain ⟨k, hk⟩ := F.binomExpansion a (b - a)
    rw [add_sub_cancel, ha, hb, zero_add, pow_two, ← mul_assoc, ← add_mul, eq_comm,
      mul_eq_zero, or_iff_left hba] at hk
    have hba' : b - a ∈ IsLocalRing.maximalIdeal S := by
      rw [show b - a = (b - ρ) - (a - ρ) by ring]
      exact sub_mem (hmax.mpr hβr) (hmax.mpr hαr)
    have h2 : F.derivative.eval a ∈ IsLocalRing.maximalIdeal S := by
      rw [eq_neg_of_add_eq_zero_left hk]
      exact neg_mem (Ideal.mul_mem_left _ _ hba')
    have h3 : F.derivative.eval ρ ∈ IsLocalRing.maximalIdeal S := by
      have h4 : ρ - a ∈ IsLocalRing.maximalIdeal S := by
        rw [← neg_sub]; exact neg_mem (hmax.mpr hαr)
      have h5 := Ideal.mem_of_dvd _ (sub_dvd_eval_sub ρ a F.derivative) h4
      simpa using add_mem h5 h2
    rw [hmax, hFe', derivative_map, eval_map_apply, hlt, h1] at h3
    exact lt_irrefl _ h3
  -- a root congruent to `r`
  obtain ⟨α, hα, hαr⟩ : ∃ α : A, (f.map i).eval α = 0 ∧ S.valuation (α - i r) < 1 := by
    by_contra! hno
    have hprod : (f.map i).eval (i r) = ((f.map i).roots.map fun α ↦ i r - α).prod :=
      (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (hf.map i) _
    have h2 : S.valuation ((f.map i).eval (i r)) = 1 := by
      rw [hprod, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      have hα0 := (mem_roots'.mp hα).2
      have hαS : α ∈ S := by
        refine FundamentalInequality.mem_of_isIntegral hS ?_
        obtain ⟨G, hG⟩ : ∃ G : V[X], G.map V.subtype = f :=
          (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr fun n ↦ ⟨⟨_, hfV n⟩, rfl⟩)
        refine ⟨G, ?_, ?_⟩
        · exact monic_of_injective V.subtype_injective (by rwa [hG])
        · have h3 : algebraMap V A = i.comp V.subtype := rfl
          rw [h3, ← eval₂_map, hG, ← eval_map]
          exact hα0
      refine le_antisymm ((S.valuation_le_one_iff _).mpr (sub_mem hir hαS)) ?_
      rw [Function.comp_apply, Valuation.map_sub_swap]
      exact hno α hα0
    rw [eval_map_apply, heq] at h2
    exact h0.ne h2
  have hfix : ∀ σ : A ≃ₐ[L] A, σ α = α := fun σ ↦ by
    refine huniq α (σ α) hα ?_ hαr ?_
    · have h2 := congrArg σ hα
      rw [map_zero, eval_map, ← AlgEquiv.coe_toAlgHom, ← AlgHom.coe_toRingHom, hom_eval₂] at h2
      rw [eval_map]
      have h3 : ((σ : A →ₐ[L] A) : A →+* A).comp i = i := AlgHom.comp_algebraMap _
      rwa [h3] at h2
    · have h2 := valuation_ringEquiv_apply_lt_one (σ : A ≃+* A) (S := S)
        (fun x hx ↦ hσ σ.symm x hx) hαr
      have h3 : σ (i r) = i r := σ.commutes r
      simpa [h3] using h2
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).mpr hfix
  refine ⟨x, ?_, ?_⟩
  · rw [← hx] at hα
    change (f.map i).eval (i x) = 0 at hα
    rw [eval_map_apply] at hα
    exact (map_eq_zero i).mp hα
  · rw [← hlt, map_sub]
    rw [← hx] at hαr
    exact hαr

/-- An element `u` with residue `1` is an `n`-th power, if `n` is a unit. -/
theorem exists_pow_eq [CharZero L] {V : ValuationSubring L} (hV : HasStableExtension V) {n : ℕ}
    (hn : V.valuation (n : L) = 1) {u : L} (hu : V.valuation (u - 1) < 1) :
    ∃ x : L, x ^ n = u ∧ V.valuation (x - 1) < 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have huV : u ∈ V := by
    have := add_mem (V.mem_of_valuation_le_one _ hu.le) (one_mem V)
    rwa [sub_add_cancel] at this
  obtain ⟨x, hx, hx1⟩ := hV.exists_root (f := X ^ n - C u) (monic_X_pow_sub_C u hn0)
    (fun m ↦ by
      rw [coeff_sub, coeff_X_pow, coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem V | exact zero_mem V | exact huV)
    (one_mem V) (by simpa [Valuation.map_sub_swap] using hu)
    (by simpa [derivative_X_pow] using hn)
  exact ⟨x, by simpa [sub_eq_zero] using hx, hx1⟩

end HasStableExtension

end SectionConjecture.Standard
