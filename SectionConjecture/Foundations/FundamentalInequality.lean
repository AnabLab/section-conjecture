import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Valuation subrings of a finite extension: the fundamental inequality

Let `L / F` be a field extension and `V` a valuation subring of `F`. A valuation subring `w` of
`L` **lies over** `V` if `w ∩ F = V`, that is `w.comap (algebraMap F L) = V`. Then `V → w` is
local (`isLocalHom_toMap`), and the residue field `κ(w)` is a `κ(V)`-algebra (`residueAlgebra`).

* `sum_le_finrank`, `sum_finrank_le`: **the fundamental inequality**. If `L / F` is finite and
  `w_1, …, w_r` are distinct valuation subrings of `L` over `V`, then
  `∑ [κ(w_i) : κ(V)] ≤ [L : F]` (N. Bourbaki, *Commutative Algebra*, Chapter VI, §8.3,
  Theorem 1; here without the ramification indices). In particular each `κ(w_i)` is finite over
  `κ(V)` (`finiteDimensional`).
* `lifts_of_mul_eq`: **Gauss's lemma** over a valuation ring. If `a ∈ V[X]` has nonzero reduction
  and `a u ∈ V[X]` for some `u ∈ F[X]`, then `u ∈ V[X]`.
* `exists_valuationSubring_aeval_eq_zero`: if `x ∈ L` is a root of `G ∈ V[X]` with
  `deg G ≤ [F(x) : F]`, and the reduction `Ḡ ∈ κ(V)[X]` is not constant, then some valuation
  subring `w` of `L` over `V` contains `x`, and `x̄ ∈ κ(w)` is a root of `Ḡ`.
  `MonogenicValuation.lean` treats the case of a monic `G` of degree `[L : F]` with `Ḡ`
  irreducible, where `w` is unique.

The proof of the fundamental inequality follows Bourbaki. Let `B` be the integral closure of `V`
in `L`. Every valuation subring `w` over `V` contains `B` (`mem_of_isIntegral`), and every
`x ∈ w` is `b / s` with `b, s ∈ B` and `s` a unit of `w` (`exists_mul_eq`): normalize an
algebraic relation of `x` over `V` so that one coefficient is a unit, and let `k₀` be the largest
such index; then `s = Σ_{k ≥ k₀} a_k x^{k - k₀}` and `s x` lie in `V[x] ∩ V[x⁻¹]`, so they are
integral over `V` (`isIntegral_of_mul_pow_eq`). Hence `𝔐_w = 𝔪_w ∩ B` is a maximal ideal of
`B`, `B → κ(w)` is onto, and distinct `w` give distinct `𝔐_w`. By the Chinese remainder theorem,
residues in `κ(w_i)` lift to elements of `B` lying in `𝔐_{w_j}` for `j ≠ i` (`exists_approx`).
Lifts of `κ(V)`-independent residues are then independent over `F`: normalize a relation so that
its coefficients lie in `V` and one of them is `1`, and reduce it in the residue field of the
valuation that this coefficient belongs to.

Searched Mathlib, TauCeti and openai/math: Mathlib has the fundamental identity for Dedekind
domains (`Ideal.sum_ramification_inertia`), and TauCeti for places of function fields, which are
discrete (`TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField`).
Neither treats arbitrary valuation rings, such as those over `𝒪_{ℂ_p}` needed here.
-/

noncomputable section

open Polynomial IsLocalRing

namespace SectionConjecture.FundamentalInequality

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {V : ValuationSubring F}

/-! ### The residue map of an extension -/

section ResidueMap

variable {w : ValuationSubring L}

/-- The map `V → w` of valuation rings, for a valuation subring `w` of `L` lying over `V`. -/
def toMap (hw : w.comap (algebraMap F L) = V) : V →+* w :=
  ((algebraMap F L).comp V.subtype).codRestrict w.toSubring fun x ↦ by
    have hx : (x : F) ∈ w.comap (algebraMap F L) := hw ▸ x.2
    exact hx

/-- `toMap` is the restriction of `algebraMap F L`. -/
@[simp]
theorem coe_toMap (hw : w.comap (algebraMap F L) = V) (x : V) :
    (toMap hw x : L) = algebraMap F L x :=
  rfl

/-- `x ∈ F` is a nonunit of `w ∩ F` exactly when its image is a nonunit of `w`. -/
theorem mem_nonunits_comap {x : F} :
    x ∈ (w.comap (algebraMap F L)).nonunits ↔ algebraMap F L x ∈ w.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero,
    map_inv₀]

/-- The image of an element of `𝔪_V` is a nonunit of `w`, for `w` lying over `V`. -/
theorem algebraMap_mem_nonunits (hw : w.comap (algebraMap F L) = V) {a : V}
    (ha : a ∈ maximalIdeal V) : algebraMap F L a ∈ w.nonunits := by
  rw [← mem_nonunits_comap, hw, ValuationSubring.coe_mem_nonunits_iff]
  exact ha

/-- **`V → w` is local** for `w` lying over `V`. -/
theorem isLocalHom_toMap (hw : w.comap (algebraMap F L) = V) : IsLocalHom (toMap hw) := by
  refine ⟨fun x hx ↦ ?_⟩
  by_contra hxu
  have hm : x ∈ maximalIdeal V := hxu
  have h1 := algebraMap_mem_nonunits hw hm
  rw [← coe_toMap hw, ValuationSubring.coe_mem_nonunits_iff] at h1
  exact h1 hx

/-- **`κ(w)` as a `κ(V)`-algebra**, for `w` lying over `V`. -/
abbrev residueAlgebra (hw : w.comap (algebraMap F L) = V) :
    Algebra (ResidueField V) (ResidueField w) :=
  haveI := isLocalHom_toMap hw
  (ResidueField.map (toMap hw)).toAlgebra

/-- The residue map `κ(V) → κ(w)` is induced by `V → w`. -/
theorem residueAlgebra_algebraMap_residue (hw : w.comap (algebraMap F L) = V) (x : V) :
    letI := residueAlgebra hw
    algebraMap (ResidueField V) (ResidueField w) (residue V x) = residue w (toMap hw x) :=
  haveI := isLocalHom_toMap hw
  ResidueField.map_residue (toMap hw) x

end ResidueMap

/-! ### Elements integral over `V` -/

section Integral

variable [Algebra V L] [IsScalarTower V F L] {w : ValuationSubring L}

/-- For a scalar tower `V → F → L`, the map `V → L` is `a ↦ algebraMap F L a`. -/
theorem algebraMap_V_apply (a : V) : algebraMap V L a = algebraMap F L (a : F) := by
  rw [IsScalarTower.algebraMap_apply V F L]
  rfl

/-- The image of `V` in `L` lies in every valuation subring `w` over `V`. -/
theorem algebraMap_V_mem (hw : w.comap (algebraMap F L) = V) (a : V) : algebraMap V L a ∈ w := by
  rw [algebraMap_V_apply, ← coe_toMap hw]
  exact (toMap hw a).2

/-- **Elements of `L` integral over `V` lie in every valuation subring over `V`**: valuation
rings are integrally closed. -/
theorem mem_of_isIntegral (hw : w.comap (algebraMap F L) = V) {b : L} (hb : IsIntegral V b) :
    b ∈ w := by
  obtain ⟨f, hmo, hf⟩ := hb
  by_contra hbw
  have hv : 1 < w.valuation b := not_le.mp fun h ↦ hbw ((w.valuation_le_one_iff _).mp h)
  rw [hmo.as_sum, eval₂_add, eval₂_finsetSum] at hf
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow] at hf
  have hlt : w.valuation (∑ i ∈ Finset.range f.natDegree, algebraMap V L (f.coeff i) * b ^ i) <
      w.valuation b ^ f.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hv)))
      fun i hi ↦ ?_
    rw [map_mul, map_pow]
    calc w.valuation (algebraMap V L (f.coeff i)) * w.valuation b ^ i
        ≤ w.valuation b ^ i :=
          mul_le_of_le_one_left zero_le
            ((w.valuation_le_one_iff _).mpr (algebraMap_V_mem hw _))
      _ < w.valuation b ^ f.natDegree :=
          pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)
  have heq := congrArg w.valuation (eq_neg_of_add_eq_zero_left hf)
  rw [map_pow, Valuation.map_neg] at heq
  exact absurd heq (ne_of_gt hlt)

omit [Algebra F L] [IsScalarTower V F L] in
/-- **Elements of `V[x] ∩ V[x⁻¹]` are integral over `V`**: if `z = g₁(x)` and `x^e z = g₂(x)`
with `deg g₂ ≤ e`, then `z` stabilizes the `V`-module spanned by `1, x, …, x^{d + e}`,
`d = deg g₁`. -/
theorem isIntegral_of_mul_pow_eq {x z : L} (g₁ g₂ : V[X]) (h₁ : aeval x g₁ = z) {e : ℕ}
    (h₂ : x ^ e * z = aeval x g₂) (hdeg : g₂.natDegree ≤ e) : IsIntegral V z := by
  set d := g₁.natDegree
  let N : Submodule V L := Submodule.span V (Set.range fun k : Fin (d + e + 1) ↦ x ^ (k : ℕ))
  have hmem : ∀ k ≤ d + e, x ^ k ∈ N := fun k hk ↦
    Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩
  have hsmul : ∀ (a : V) (k : ℕ), k ≤ d + e → algebraMap V L a * x ^ k ∈ N := fun a k hk ↦ by
    rw [← Algebra.smul_def]
    exact N.smul_mem a (hmem k hk)
  refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span (Set.finite_range _)) z ?_
  · intro h
    have h0 := hmem 0 (Nat.zero_le _)
    rw [h, Submodule.mem_bot, pow_zero] at h0
    exact one_ne_zero h0
  · intro n hn
    induction hn using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [smul_eq_mul]
      by_cases hk : e ≤ (k : ℕ)
      · have hz : z * x ^ (k : ℕ) = x ^ ((k : ℕ) - e) * aeval x g₂ := by
          rw [← h₂, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, mul_comm]
        rw [hz, aeval_eq_sum_range, Finset.mul_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Algebra.smul_def, mul_left_comm, ← pow_add]
        exact hsmul _ _ (by have := k.2; omega)
      · have hz : z * x ^ (k : ℕ) = x ^ (k : ℕ) * aeval x g₁ := by rw [h₁, mul_comm]
        rw [hz, aeval_eq_sum_range, Finset.mul_sum]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [Algebra.smul_def, mul_left_comm, ← pow_add]
        exact hsmul _ _ (by omega)
    | zero => rw [smul_zero]; exact N.zero_mem
    | add y₁ y₂ _ _ h₁ h₂ => rw [smul_add]; exact N.add_mem h₁ h₂
    | smul a y _ hy => rw [smul_comm]; exact N.smul_mem a hy

omit [Algebra V L] [IsScalarTower V F L] in
/-- **Normal form of a polynomial over `F`**: a nonzero `f ∈ F[X]` is `c g` with `c ∈ F^×` and
`g ∈ V[X]` having a coefficient `1`. Take `c` a coefficient of `f` of largest valuation. -/
theorem exists_normalize {f : F[X]} (hf : f ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ g : V[X], (∃ i, g.coeff i = 1) ∧ f = C c * g.map (algebraMap V F) := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image f.support (fun i ↦ V.valuation (f.coeff i))
    (support_nonempty.mpr hf)
  have hc : f.coeff i₀ ≠ 0 := mem_support_iff.mp hi₀
  have hvc : 0 < V.valuation (f.coeff i₀) := (Valuation.pos_iff _).mpr hc
  have hmem : ∀ n, (C (f.coeff i₀)⁻¹ * f).coeff n ∈ Set.range (algebraMap V F) := fun n ↦ by
    rw [coeff_C_mul]
    by_cases hn : n ∈ f.support
    · refine ⟨⟨(f.coeff i₀)⁻¹ * f.coeff n, (V.valuation_le_one_iff _).mp ?_⟩, rfl⟩
      rw [Valuation.map_mul, map_inv₀, inv_mul_le_one₀ hvc]
      exact hmax n hn
    · rw [notMem_support_iff.mp hn, mul_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨g, hg⟩ := (lifts_iff_coeff_lifts _).mpr hmem
  rw [coe_mapRingHom] at hg
  refine ⟨f.coeff i₀, hc, g, ⟨i₀, Subtype.ext ?_⟩, ?_⟩
  · have h := congrArg (coeff · i₀) hg
    simp only [coeff_map, coeff_C_mul] at h
    rw [inv_mul_cancel₀ hc] at h
    exact h
  · rw [hg, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

/-- **Every element of `w` is a quotient of integral elements**: for `x ∈ w` there are `s, b`
integral over `V` with `s` a unit of `w` and `x s = b`. Normalize an algebraic relation
`Σ a_k x^k = 0` over `V` so that one coefficient is a unit, and let `k₀` be the largest index of a
unit coefficient. Then `s = Σ_{k ≥ k₀} a_k x^{k - k₀}` reduces to `ā_{k₀} ≠ 0`, and `s` and
`s x` lie in `V[x] ∩ V[x⁻¹]`, since `x^{k₀} s = - Σ_{k < k₀} a_k x^k`. -/
theorem exists_mul_eq [Algebra.IsAlgebraic F L] (hw : w.comap (algebraMap F L) = V) {x : L}
    (hx : x ∈ w) : ∃ s b : L, IsIntegral V s ∧ IsIntegral V b ∧ w.valuation s = 1 ∧ x * s = b := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨1, 0, isIntegral_one, isIntegral_zero, map_one _, by rw [zero_mul]⟩
  -- a relation over `V` with a coefficient `1`
  obtain ⟨f₀, hf₀, hf₀x⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  obtain ⟨c, hc, f, ⟨i₀, hi₀⟩, rfl⟩ := exists_normalize (V := V) hf₀
  have hfx : aeval x f = 0 := by
    rw [map_mul, aeval_C, aeval_map_algebraMap] at hf₀x
    exact (mul_eq_zero.mp hf₀x).resolve_left ((_root_.map_ne_zero _).mpr hc)
  -- `k₀`: the largest index of a unit coefficient
  set n := f.natDegree
  have hi₀n : i₀ ≤ n := le_natDegree_of_ne_zero (by rw [hi₀]; exact one_ne_zero)
  set S := (Finset.range (n + 1)).filter fun k ↦ IsUnit (f.coeff k)
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀n), by rw [hi₀]; exact isUnit_one⟩⟩
  set k₀ := S.max' hS
  have hk₀S := S.max'_mem hS
  have hk₀n : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀S).1)
  have hk₀u : IsUnit (f.coeff k₀) := (Finset.mem_filter.mp hk₀S).2
  have hgt : ∀ k, k₀ < k → f.coeff k ∈ maximalIdeal V := fun k hk ↦ by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hku
    by_cases hkn : k ≤ n
    · exact absurd (S.le_max' k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkn), hku⟩)) (not_le.mpr hk)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hkn)] at hku
      exact not_isUnit_zero hku
  -- `s = g₁(x)` and `x^{k₀} s = g₂(x)`
  set g₁ : V[X] := ∑ k ∈ Finset.Ico k₀ (n + 1), C (f.coeff k) * X ^ (k - k₀)
  set g₂ : V[X] := -∑ k ∈ Finset.range k₀, C (f.coeff k) * X ^ k
  set s := aeval x g₁
  have hsum : aeval x f = ∑ k ∈ Finset.range (n + 1), algebraMap V L (f.coeff k) * x ^ k := by
    rw [aeval_eq_sum_range]
    simp only [Algebra.smul_def, n]
  have h₂ : x ^ k₀ * s = aeval x g₂ := by
    have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ algebraMap V L (f.coeff k) * x ^ k)
      (Nat.le_succ_of_le hk₀n)
    rw [← hsum, hfx] at hsplit
    simp only [s, g₁, g₂, map_sum, map_neg, map_mul, aeval_C, map_pow, aeval_X, Finset.mul_sum]
    rw [eq_neg_iff_add_eq_zero, add_comm, ← hsplit]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hk).1]
  have hdeg : g₂.natDegree ≤ k₀ - 1 := by
    rw [natDegree_neg]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.mp hk
    omega
  -- `s` is a unit of `w`: it reduces to `ā_{k₀}`
  have hvs : w.valuation s = 1 := by
    have hs : s = algebraMap V L (f.coeff k₀) +
        ∑ k ∈ Finset.Ico (k₀ + 1) (n + 1), algebraMap V L (f.coeff k) * x ^ (k - k₀) := by
      simp only [s, g₁, map_sum, map_mul, aeval_C, map_pow, aeval_X]
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hk₀n), Nat.sub_self, pow_zero,
        mul_one]
    have h1 : w.valuation (algebraMap V L (f.coeff k₀)) = 1 := by
      rw [algebraMap_V_apply, ← coe_toMap hw]
      have := isLocalHom_toMap hw
      exact (w.valuation_eq_one_iff _).mp (hk₀u.map (toMap hw))
    have h2 : w.valuation (∑ k ∈ Finset.Ico (k₀ + 1) (n + 1),
        algebraMap V L (f.coeff k) * x ^ (k - k₀)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun k hk ↦ ?_
      have hk' := (Finset.mem_Ico.mp hk).1
      rw [map_mul, map_pow]
      have hm := algebraMap_mem_nonunits hw (hgt k (by omega))
      rw [ValuationSubring.mem_nonunits_iff, ← algebraMap_V_apply] at hm
      exact (mul_le_of_le_one_right zero_le
        (pow_le_one₀ zero_le ((w.valuation_le_one_iff _).mpr hx))).trans_lt hm
    rw [hs, Valuation.map_add_eq_of_lt_left _ (h1.symm ▸ h2), h1]
  -- `k₀ ≥ 1`, since otherwise `s = 0`
  have hk₀ : 1 ≤ k₀ := by
    by_contra h
    have hk0 : k₀ = 0 := by omega
    have hs0 : s = 0 := by
      have h := h₂
      simp only [hk0, pow_zero, one_mul, g₂, Finset.range_zero, Finset.sum_empty, neg_zero,
        map_zero] at h
      exact h
    rw [hs0, map_zero] at hvs
    exact zero_ne_one hvs
  refine ⟨s, x * s, isIntegral_of_mul_pow_eq g₁ g₂ rfl h₂ (hdeg.trans (Nat.sub_le _ _)),
    isIntegral_of_mul_pow_eq (X * g₁) g₂ (by rw [map_mul, aeval_X]) (e := k₀ - 1) ?_ hdeg,
    hvs, rfl⟩
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk₀, h₂]

end Integral

/-! ### The fundamental inequality -/

section Fundamental

variable [Algebra V L] [IsScalarTower V F L] [Algebra.IsAlgebraic F L]

/-- The inclusion `B → w` of the integral closure of `V` in `L` into a valuation subring over
`V`. -/
def closureMap {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V) :
    integralClosure V L →+* w :=
  (integralClosure V L).val.toRingHom.codRestrict w.toSubring fun b ↦ mem_of_isIntegral hw b.2

/-- `𝔐_w = 𝔪_w ∩ B`. -/
abbrev closureIdeal {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V) :
    Ideal (integralClosure V L) :=
  (maximalIdeal w).comap (closureMap hw)

omit [Algebra.IsAlgebraic F L] in
/-- An integral element `b` lies in `𝔐_w` exactly when it is a nonunit of `w`. -/
theorem mem_closureIdeal {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V)
    (b : integralClosure V L) : b ∈ closureIdeal hw ↔ (b : L) ∈ w.nonunits := by
  rw [Ideal.mem_comap, ← ValuationSubring.coe_mem_nonunits_iff]
  rfl

omit [Algebra.IsAlgebraic F L] in
/-- **`𝔐_w` is a maximal ideal of `B`**: `B` is integral over `V` and `𝔐_w ∩ V = 𝔪_V`. -/
theorem isMaximal_closureIdeal {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V) :
    (closureIdeal hw).IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := V) _ ?_
  have : Ideal.under V (closureIdeal hw) = maximalIdeal V := by
    ext a
    rw [Ideal.under, Ideal.mem_comap, mem_closureIdeal, ← ValuationSubring.coe_mem_nonunits_iff]
    change algebraMap V L a ∈ w.nonunits ↔ _
    rw [algebraMap_V_apply, ← mem_nonunits_comap, hw]
  rw [this]
  exact maximalIdeal.isMaximal V

/-- **Distinct valuation subrings over `V` have distinct ideals `𝔐_w`**: if `𝔐_w = 𝔐_{w'}`,
every `x = b/s ∈ w` (`exists_mul_eq`) lies in `w'`, since `s ∉ 𝔐_{w'}` is a unit of `w'`. -/
theorem le_of_closureIdeal_eq {w w' : ValuationSubring L} (hw : w.comap (algebraMap F L) = V)
    (hw' : w'.comap (algebraMap F L) = V) (h : closureIdeal hw = closureIdeal hw') : w ≤ w' := by
  intro x hx
  obtain ⟨s, b, hs, hb, hvs, hxs⟩ := exists_mul_eq hw hx
  have hsw' : s ∈ w' := mem_of_isIntegral hw' hs
  have hs' : (⟨s, hs⟩ : integralClosure V L) ∉ closureIdeal hw' := by
    rw [← h, mem_closureIdeal, ValuationSubring.mem_nonunits_iff, hvs]
    exact lt_irrefl _
  rw [mem_closureIdeal, ValuationSubring.mem_nonunits_iff] at hs'
  have hv1 : w'.valuation s = 1 :=
    le_antisymm ((w'.valuation_le_one_iff _).mpr hsw') (not_lt.mp hs')
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
  have hx' : x = b * s⁻¹ := by rw [← hxs, mul_inv_cancel_right₀ hs0]
  rw [hx']
  refine w'.mul_mem _ _ (mem_of_isIntegral hw' hb) ((w'.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, hv1, inv_one]

/-- **`B → κ(w)` is onto**: for `x = b/s ∈ w`, invert `s` modulo the maximal ideal `𝔐_w`. -/
theorem exists_residue_closureMap_eq {w : ValuationSubring L} (hw : w.comap (algebraMap F L) = V)
    (r : ResidueField w) : ∃ b : integralClosure V L, residue w (closureMap hw b) = r := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective r
  obtain ⟨s, b, hs, hb, hvs, hxs⟩ := exists_mul_eq hw hx
  have hs' : (⟨s, hs⟩ : integralClosure V L) ∉ closureIdeal hw := by
    rw [mem_closureIdeal, ValuationSubring.mem_nonunits_iff, hvs]
    exact lt_irrefl _
  obtain ⟨t, m, hm, htm⟩ := (isMaximal_closureIdeal hw).exists_inv hs'
  refine ⟨⟨b, hb⟩ * t, ?_⟩
  have hm' : residue w (closureMap hw m) = 0 := (residue_eq_zero_iff _).mpr hm
  have hst : closureMap hw t * closureMap hw ⟨s, hs⟩ = 1 - closureMap hw m := by
    rw [← map_mul, ← map_one (closureMap hw), ← htm, map_add, add_sub_cancel_right]
  have hb' : closureMap hw ⟨b, hb⟩ = ⟨x, hx⟩ * closureMap hw ⟨s, hs⟩ :=
    Subtype.ext (by simp [closureMap, ← hxs])
  rw [map_mul, hb', mul_assoc, mul_comm (closureMap hw ⟨s, hs⟩), hst, map_mul, map_sub, hm',
    map_one, sub_zero, mul_one]

/-- **Approximation**: for distinct valuation subrings `w_i` over `V` and a residue `r ∈ κ(w_{i₀})`,
there is `y ∈ w_{i₀}` with residue `r` lying in `𝔪_{w_i}` for every `i ≠ i₀`. By the Chinese
remainder theorem for the maximal ideals `𝔐_{w_i}` of `B`. -/
theorem exists_approx {ι : Type*} [Finite ι] {w : ι → ValuationSubring L}
    (hw : ∀ i, (w i).comap (algebraMap F L) = V) (hinj : Function.Injective w) (i₀ : ι)
    (r : ResidueField (w i₀)) :
    ∃ y : L, ∃ hy : y ∈ w i₀, residue (w i₀) ⟨y, hy⟩ = r ∧ ∀ i, i ≠ i₀ → y ∈ (w i).nonunits := by
  classical
  have hcop : Pairwise fun i i' ↦ IsCoprime (closureIdeal (hw i)) (closureIdeal (hw i')) :=
    fun i i' hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr ((isMaximal_closureIdeal (hw i)).coprime_of_ne
      (isMaximal_closureIdeal (hw i')) fun h ↦ hne (hinj (le_antisymm
        (le_of_closureIdeal_eq (hw i) (hw i') h) (le_of_closureIdeal_eq (hw i') (hw i) h.symm))))
  obtain ⟨b₀, hb₀⟩ := exists_residue_closureMap_eq (hw i₀) r
  obtain ⟨b, hb⟩ := Ideal.exists_forall_sub_mem_ideal hcop (Pi.single i₀ b₀)
  refine ⟨b, mem_of_isIntegral (hw i₀) b.2, ?_, fun i hi ↦ ?_⟩
  · have h := hb i₀
    rw [Pi.single_eq_same] at h
    have h' : residue (w i₀) (closureMap (hw i₀) (b - b₀)) = 0 := (residue_eq_zero_iff _).mpr h
    rw [map_sub, map_sub, sub_eq_zero, hb₀] at h'
    exact h'
  · have h := hb i
    rw [Pi.single_eq_of_ne hi, sub_zero, mem_closureIdeal] at h
    exact h

end Fundamental

/-- **The fundamental inequality**, for independent families of residues (N. Bourbaki,
*Commutative Algebra*, Chapter VI, §8.3, Theorem 1). Let `L / F` be finite, `w_i` distinct
valuation subrings of `L` over `V`, and for each `i` let `z_i` be `m_i` elements of `κ(w_i)`
independent over `κ(V)`. Then `∑ m_i ≤ [L : F]`. -/
theorem sum_le_finrank [FiniteDimensional F L] {ι : Type*} [Fintype ι]
    {w : ι → ValuationSubring L} (hw : ∀ i, (w i).comap (algebraMap F L) = V)
    (hinj : Function.Injective w) {m : ι → ℕ} (z : ∀ i, Fin (m i) → ResidueField (w i))
    (hz : ∀ i, letI := residueAlgebra (hw i); LinearIndependent (ResidueField V) (z i)) :
    ∑ i, m i ≤ Module.finrank F L := by
  classical
  let : Algebra V L := ((algebraMap F L).comp (algebraMap V F)).toAlgebra
  have : IsScalarTower V F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
  -- lifts of the residues, in `𝔪_{w_i}` for the other `i`
  choose y hyw hyr hyn using fun q : (Σ i, Fin (m i)) ↦ exists_approx hw hinj q.1 (z q.1 q.2)
  have hli : LinearIndependent F y := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨q₁, hq₁⟩ := hne
    obtain ⟨⟨i₀, k₀⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun q ↦ V.valuation (c q)) ⟨q₁, Finset.mem_univ _⟩
    set q₀ : (Σ i, Fin (m i)) := ⟨i₀, k₀⟩
    have hc0 : c q₀ ≠ 0 := fun h0 ↦ hq₁ (by simpa [h0] using hmax q₁ (Finset.mem_univ _))
    have hvc : 0 < V.valuation (c q₀) := (Valuation.pos_iff _).mpr hc0
    -- the normalized coefficients `c / c q₀` lie in `V`
    have hb : ∀ q, c q / c q₀ ∈ V := fun q ↦ (V.valuation_le_one_iff _).mp (by
      rw [map_div₀, div_le_one₀ hvc]
      exact hmax q (Finset.mem_univ _))
    have hyw' : ∀ q, y q ∈ w i₀ := fun q ↦ by
      by_cases hq : q.1 = i₀
      · rw [← hq]
        exact hyw q
      · exact ValuationSubring.nonunits_subset (hyn q i₀ (Ne.symm hq))
    -- the normalized relation, in `w i₀`
    set T : w i₀ := ∑ q, toMap (hw i₀) ⟨_, hb q⟩ * ⟨y q, hyw' q⟩
    have hT : T = 0 := by
      refine Subtype.ext ?_
      have h1 : (T : L) = (c q₀)⁻¹ • ∑ q, c q • y q := by
        simp only [T, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_toMap,
          Algebra.smul_def, div_eq_inv_mul, map_mul, Finset.mul_sum, mul_assoc]
      rw [h1, hc, smul_zero]
      rfl
    -- its residue in `κ(w i₀)`
    let := residueAlgebra (hw i₀)
    have hres : ∑ k, residue V ⟨_, hb ⟨i₀, k⟩⟩ • z i₀ k = 0 := by
      have h := congrArg (residue (w i₀)) hT
      rw [map_zero, map_sum, Fintype.sum_sigma, Finset.sum_eq_single i₀] at h
      · rw [← h]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul, ← residueAlgebra_algebraMap_residue, ← Algebra.smul_def]
        congr 1
        exact (hyr ⟨i₀, k⟩).symm
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_mul]
        refine mul_eq_zero_of_right _ ((residue_eq_zero_iff _).mpr ?_)
        rw [← ValuationSubring.coe_mem_nonunits_iff]
        exact hyn ⟨i, k⟩ i₀ (Ne.symm hi)
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h0 := Fintype.linearIndependent_iff.mp (hz i₀) _ hres k₀
    have h1 : (⟨_, hb q₀⟩ : V) = 1 := Subtype.ext (div_self hc0)
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have h := hli.fintype_card_le_finrank
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

/-- **The residue field of an extension is finite** over `κ(V)`, of degree at most `[L : F]`:
the case of one valuation of the fundamental inequality. -/
theorem finiteDimensional [FiniteDimensional F L] {w : ValuationSubring L}
    (hw : w.comap (algebraMap F L) = V) :
    letI := residueAlgebra hw
    FiniteDimensional (ResidueField V) (ResidueField w) := by
  let := residueAlgebra hw
  refine Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt
    (rank_le (n := Module.finrank F L) fun s hs ↦ ?_) Cardinal.natCast_lt_aleph0)
  have h := sum_le_finrank (ι := Unit) (w := fun _ ↦ w) (fun _ ↦ hw) (fun _ _ _ ↦ rfl)
    (m := fun _ ↦ s.card) (fun _ k ↦ (s.equivFin.symm k : ResidueField w))
    (fun _ ↦ hs.comp _ s.equivFin.symm.injective)
  simpa using h

/-- **The fundamental inequality** (N. Bourbaki, *Commutative Algebra*, Chapter VI, §8.3,
Theorem 1, without the ramification indices). Let `L / F` be finite and `w_i` distinct valuation
subrings of `L` over `V`. Then `∑ [κ(w_i) : κ(V)] ≤ [L : F]`. -/
theorem sum_finrank_le [FiniteDimensional F L] {ι : Type*} [Fintype ι]
    {w : ι → ValuationSubring L} (hw : ∀ i, (w i).comap (algebraMap F L) = V)
    (hinj : Function.Injective w) :
    ∑ i, (letI := residueAlgebra (hw i)
      Module.finrank (ResidueField V) (ResidueField (w i))) ≤ Module.finrank F L := by
  have key : ∀ i, letI := residueAlgebra (hw i)
      ∃ z : Fin (Module.finrank (ResidueField V) (ResidueField (w i))) → ResidueField (w i),
        LinearIndependent (ResidueField V) z := fun i ↦ by
    let := residueAlgebra (hw i)
    have := finiteDimensional (hw i)
    exact ⟨_, (Module.finBasis _ _).linearIndependent⟩
  choose z hz using key
  exact sum_le_finrank hw hinj z hz

/-! ### Gauss's lemma and extensions containing a root -/

/-- **Gauss's lemma** over a valuation ring: if `a ∈ V[X]` has nonzero reduction and `a u ∈ V[X]`
for some `u ∈ F[X]`, then `u ∈ V[X]`. Otherwise write `u = c g` with `g ∈ V[X]` having a
coefficient `1` and `c⁻¹ ∈ 𝔪_V`; then `a g = c⁻¹ (a u)` reduces to `ā ḡ = 0` in `κ(V)[X]`. -/
theorem lifts_of_mul_eq {a b : V[X]} (ha : a.map (residue V) ≠ 0) {u : F[X]}
    (h : a.map (algebraMap V F) * u = b.map (algebraMap V F)) :
    ∃ u' : V[X], u = u'.map (algebraMap V F) := by
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨0, by rw [Polynomial.map_zero]⟩
  obtain ⟨c, hc, g, ⟨i, hi⟩, rfl⟩ := exists_normalize (V := V) hu
  by_cases hcV : c ∈ V
  · exact ⟨C ⟨c, hcV⟩ * g, by rw [Polynomial.map_mul, map_C]; rfl⟩
  exfalso
  have hc' : c⁻¹ ∈ V := (V.mem_or_inv_mem c).resolve_left hcV
  have hcm : (⟨c⁻¹, hc'⟩ : V) ∈ maximalIdeal V := by
    rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
    exact Or.inr hcV
  have hag : a * g = C ⟨c⁻¹, hc'⟩ * b := by
    refine Polynomial.map_injective (algebraMap V F) (IsFractionRing.injective V F) ?_
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, ← h, ← mul_assoc, mul_comm (C _),
      mul_assoc, ← mul_assoc (C _), ← C_mul]
    change _ = _ * (C (c⁻¹ * c) * _)
    rw [inv_mul_cancel₀ hc, C_1, one_mul]
  have hred := congrArg (Polynomial.map (residue V)) hag
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, (residue_eq_zero_iff _).mpr hcm, C_0,
    zero_mul] at hred
  have hg : g.map (residue V) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (coeff · i) h0
    simp only [coeff_map, hi, map_one, coeff_zero] at h1
    exact one_ne_zero h1
  exact mul_ne_zero ha hg hred

/-- **An extension of `V` containing a root.** Let `x ∈ L` be a root of `G ∈ V[X]` with
`deg G ≤ [F(x) : F]`, whose reduction `Ḡ ∈ κ(V)[X]` is not constant. Then some valuation subring
`w` of `L` over `V` contains `x`, and `x̄ ∈ κ(w)` is a root of `Ḡ`.

Proof: `G` is a scalar multiple of the minimal polynomial of `x`, so by Gauss's lemma
(`lifts_of_mul_eq`) the kernel of `V[X] → L`, `X ↦ x`, is `G V[X]`. Hence `q(x) ↦ q̄ mod Ḡ` is a
well-defined map from `V[x]` onto the nonzero ring `κ(V)[X]/(Ḡ)`. A valuation subring `w ⊇ V[x]`
in which its kernel consists of nonunits (`Ideal.image_subset_nonunits_valuationSubring`) lies
over `V`, since `𝔪_V` lies in that kernel. -/
theorem exists_valuationSubring_aeval_eq_zero {x : L} (G : V[X])
    (hG : aeval x (G.map (algebraMap V F)) = 0) (hdeg : G.natDegree ≤ (minpoly F x).natDegree)
    (hred : 0 < (G.map (residue V)).natDegree) :
    ∃ w : ValuationSubring L, ∃ hw : w.comap (algebraMap F L) = V, ∃ hx : x ∈ w,
      letI := residueAlgebra hw
      aeval (residue w ⟨x, hx⟩) (G.map (residue V)) = 0 := by
  classical
  set Gbar := G.map (residue V)
  have hinjV := IsFractionRing.injective V F
  have hGbar0 : Gbar ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hred; exact lt_irrefl _ hred
  have hG0 : G.map (algebraMap V F) ≠ 0 := fun h ↦ hGbar0 (by
    simp only [Gbar, (Polynomial.map_eq_zero_iff hinjV).mp h, Polynomial.map_zero])
  have hxint : IsIntegral F x := (isAlgebraic_iff_isIntegral).mp ⟨_, hG0, hG⟩
  -- the kernel of `q ↦ q(x)` reduces into `Ḡ κ(V)[X]`
  have hker : ∀ f : V[X], aeval x (f.map (algebraMap V F)) = 0 → Gbar ∣ f.map (residue V) := by
    intro f hf
    have hGeq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxint)
      (minpoly.dvd F x hG) (by rwa [natDegree_map_eq_of_injective hinjV])
    obtain ⟨u₀, hu₀⟩ := minpoly.dvd F x hf
    set lc := (G.map (algebraMap V F)).leadingCoeff
    have hlc : lc ≠ 0 := leadingCoeff_ne_zero.mpr hG0
    have hmul : G.map (algebraMap V F) * (C lc⁻¹ * u₀) = f.map (algebraMap V F) := by
      rw [hu₀, hGeq, mul_comm (C lc), mul_assoc, ← mul_assoc (C lc), ← C_mul,
        mul_inv_cancel₀ hlc, C_1, one_mul]
    obtain ⟨u', hu'⟩ := lifts_of_mul_eq hGbar0 hmul
    have hf' : f = G * u' := Polynomial.map_injective _ hinjV (by
      rw [Polynomial.map_mul, ← hu', hmul])
    exact ⟨u'.map (residue V), by rw [hf', Polynomial.map_mul]⟩
  -- the ring `V[x]` and its reduction to `κ(V)[X]/(Ḡ)`
  let ev : V[X] →+* L := eval₂RingHom ((algebraMap F L).comp (algebraMap V F)) x
  have hev : ∀ f : V[X], ev f = aeval x (f.map (algebraMap V F)) := fun f ↦ by
    rw [aeval_def, eval₂_map]
    rfl
  let g : V[X] →+* AdjoinRoot Gbar := (AdjoinRoot.mk Gbar).comp (mapRingHom (residue V))
  have hkerle : RingHom.ker ev.rangeRestrict ≤ RingHom.ker g := fun f hf ↦ by
    rw [RingHom.mem_ker] at hf ⊢
    have h0 : ev f = 0 := congrArg Subtype.val hf
    rw [hev] at h0
    exact AdjoinRoot.mk_eq_zero.mpr (hker f h0)
  let red : ev.range →+* AdjoinRoot Gbar :=
    (RingHom.liftOfSurjective ev.rangeRestrict ev.rangeRestrict_surjective) ⟨g, hkerle⟩
  have hred_ev : ∀ f, red (ev.rangeRestrict f) = g f := fun f ↦
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ f
  have : Nontrivial (AdjoinRoot Gbar) := AdjoinRoot.nontrivial Gbar (by
    rw [degree_eq_natDegree hGbar0]
    exact_mod_cast hred.ne')
  obtain ⟨w, hAw, hnon⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (RingHom.ker red) (RingHom.ker_ne_top red)
  have hmemA : ∀ f, ev f ∈ w := fun f ↦ hAw ⟨f, rfl⟩
  have hVw : ∀ a : V, algebraMap F L a ∈ w := fun a ↦ by
    simpa [ev] using hmemA (C a)
  have hmax : ∀ a : V, a ∈ maximalIdeal V → algebraMap F L a ∈ w.nonunits := fun a ha ↦ by
    have hk : ev.rangeRestrict (C a) ∈ RingHom.ker red := by
      rw [RingHom.mem_ker, hred_ev]
      simp [g, (residue_eq_zero_iff a).mpr ha]
    simpa [ev] using hnon ⟨_, hk, rfl⟩
  have hw : w.comap (algebraMap F L) = V := by
    ext a
    rw [ValuationSubring.mem_comap]
    refine ⟨fun ha ↦ ?_, fun ha ↦ hVw ⟨a, ha⟩⟩
    by_contra haV
    have hai : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left haV
    have haim : (⟨a⁻¹, hai⟩ : V) ∈ maximalIdeal V := by
      rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.inv_mem_nonunits_iff]
      exact Or.inr haV
    have ha0 : algebraMap F L a ≠ 0 := by
      rw [_root_.map_ne_zero]
      rintro rfl
      exact haV V.zero_mem
    have h1 := hmax _ haim
    rw [ValuationSubring.mem_nonunits_iff] at h1
    change w.valuation (algebraMap F L a⁻¹) < 1 at h1
    rw [map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).mpr ha0)] at h1
    exact not_le.mpr h1 ((w.valuation_le_one_iff _).mpr ha)
  have hx : x ∈ w := by simpa [ev] using hmemA X
  refine ⟨w, hw, hx, ?_⟩
  let := residueAlgebra hw
  have hcomp : (algebraMap (ResidueField V) (ResidueField w)).comp (residue V) =
      (residue w).comp (toMap hw) :=
    RingHom.ext fun a ↦ residueAlgebra_algebraMap_residue hw a
  have hzero : eval₂ (toMap hw) ⟨x, hx⟩ G = 0 := by
    refine Subtype.ext ?_
    have h := hom_eval₂ G (toMap hw) w.subtype ⟨x, hx⟩
    rw [ValuationSubring.coe_subtype] at h
    rw [h]
    change eval₂ ((algebraMap F L).comp (algebraMap V F)) x G = 0
    rw [← hG, aeval_def, eval₂_map]
  rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, hzero, map_zero]

end SectionConjecture.FundamentalInequality
