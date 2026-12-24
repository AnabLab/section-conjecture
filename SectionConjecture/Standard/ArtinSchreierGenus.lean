import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Ported.WeilCurves.Hurwitz.Main
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# The genus of an Artin–Schreier curve

test
-/

noncomputable section

open Module Polynomial
open scoped IntermediateField

namespace SectionConjecture.ArtinSchreierGenus

open WeilCurves.FunctionField

/-- The places of `WeilCurves`. -/
local notation "WPlace" => WeilCurves.FunctionField.Place

/-! ### Orders of sums -/

section Sums

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k] [IsFunctionField k K]
  (P : WPlace k K)

/-- The ultrametric inequality for a finite sum. -/
theorem le_ord_sum {ι : Type*} (s : Finset ι) (f : ι → K) (m : ℤ)
    (h : ∀ i ∈ s, f i = 0 ∨ m ≤ P.ord (f i)) :
    ∑ i ∈ s, f i = 0 ∨ m ≤ P.ord (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    by_cases hs : f a + ∑ i ∈ s, f i = 0
    · exact Or.inl hs
    refine Or.inr ?_
    have := P.min_le_ord_add hs
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (by rw [h1, h2, add_zero]) hs
    · rw [h1, zero_add]; exact h2
    · rw [h2, add_zero]; exact h1
    · omega

/-- A finite sum has the order of its unique term of smallest order. -/
theorem ord_sum_eq_of_lt {ι : Type*} (s : Finset ι) (f : ι → K) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hf : f i₀ ≠ 0) (h : ∀ i ∈ s, i ≠ i₀ → f i = 0 ∨ P.ord (f i₀) < P.ord (f i)) :
    ∑ i ∈ s, f i ≠ 0 ∧ P.ord (∑ i ∈ s, f i) = P.ord (f i₀) := by
  classical
  rw [← Finset.add_sum_erase s f hi₀]
  have hr := le_ord_sum P (s.erase i₀) f (P.ord (f i₀) + 1) fun i hi ↦ by
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
    rcases h i hi hne with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (by omega)
  by_cases hg : ∑ i ∈ s.erase i₀, f i = 0
  · rw [hg, add_zero]; exact ⟨hf, rfl⟩
  have hlt := hr.resolve_left hg
  refine ⟨fun h0 ↦ ?_, P.ord_add_eq_of_lt hf hg (by omega)⟩
  rw [add_eq_zero_iff_eq_neg'] at h0
  rw [h0, P.ord_neg] at hlt
  omega

/-- If the nonzero terms of a finite sum have pairwise distinct orders, the sum is nonzero as soon
as one term is, and its order is at most the order of every nonzero term. -/
theorem ord_sum_le_of_injOn {ι : Type*} (s : Finset ι) (f : ι → K)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → P.ord (f i) = P.ord (f j) → i = j)
    {i : ι} (hi : i ∈ s) (hfi : f i ≠ 0) :
    ∑ j ∈ s, f j ≠ 0 ∧ P.ord (∑ j ∈ s, f j) ≤ P.ord (f i) := by
  classical
  obtain ⟨i₀, hi₀, hmin⟩ := (s.filter fun j ↦ f j ≠ 0).exists_min_image (fun j ↦ P.ord (f j))
    ⟨i, Finset.mem_filter.mpr ⟨hi, hfi⟩⟩
  obtain ⟨hi₀s, hf₀⟩ := Finset.mem_filter.mp hi₀
  have h := ord_sum_eq_of_lt P s f hi₀s hf₀ fun j hj hne ↦ by
    by_cases hj0 : f j = 0
    · exact Or.inl hj0
    refine Or.inr (lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨hj, hj0⟩)) fun heq ↦ ?_)
    exact hne (hinj j hj i₀ hi₀s hj0 hf₀ heq.symm)
  exact ⟨h.1, h.2 ▸ hmin i (Finset.mem_filter.mpr ⟨hi, hfi⟩)⟩

/-- At a pole `t` of order `m`, a nonzero polynomial over `k` in `t` has a pole of order
`m · deg`. -/
theorem ord_aeval_of_ord_neg {t : K} {m : ℤ} (hm : 0 < m) (ht : P.ord t = -m) {Q : k[X]}
    (hQ : Q ≠ 0) : P.ord (aeval t Q) = -(m * Q.natDegree) := by
  have ht0 : t ≠ 0 := by rintro rfl; rw [P.ord_zero] at ht; omega
  have hterm : ∀ i, Q.coeff i ≠ 0 → Q.coeff i • t ^ i ≠ 0 ∧
      P.ord (Q.coeff i • t ^ i) = -(m * i) := fun i hi ↦ by
    have hc : algebraMap k K (Q.coeff i) ≠ 0 := (_root_.map_ne_zero _).mpr hi
    rw [Algebra.smul_def]
    refine ⟨mul_ne_zero hc (pow_ne_zero _ ht0), ?_⟩
    rw [P.ord_mul hc (pow_ne_zero _ ht0), P.ord_algebraMap_base, P.ord_pow, ht]
    ring
  have hlead : Q.coeff Q.natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQ
  rw [aeval_eq_sum_range]
  have h := ord_sum_eq_of_lt P (Finset.range (Q.natDegree + 1)) (fun i ↦ Q.coeff i • t ^ i)
    (Finset.self_mem_range_succ _) (hterm _ hlead).1 fun i hi hne ↦ by
      by_cases hi0 : Q.coeff i = 0
      · exact Or.inl (by simp [hi0])
      refine Or.inr ?_
      rw [(hterm _ hlead).2, (hterm _ hi0).2]
      have : i < Q.natDegree := by
        have := Finset.mem_range.mp hi; omega
      have : (i : ℤ) < Q.natDegree := by exact_mod_cast this
      nlinarith
  rw [h.2, (hterm _ hlead).2]

end Sums

/-! ### The rational function field `k(x)` -/

section Rational

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The generator of `k(x)` generates `k(x)`. -/
theorem adjoin_gen_eq_top (x : F) : k⟮IntermediateField.AdjoinSimple.gen k x⟯ = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  rfl

theorem transcendental_gen {x : F} (hx : Transcendental k x) :
    Transcendental k (IntermediateField.AdjoinSimple.gen k x) := by
  rw [← IntermediateField.AdjoinSimple.algebraMap_gen k x] at hx
  exact (transcendental_algebraMap_iff (algebraMap k⟮x⟯ F).injective).mp hx

/-- `k(x)` is a function field over `k`. -/
theorem isFunctionField_adjoin {x : F} (hx : Transcendental k x) : IsFunctionField k k⟮x⟯ := by
  refine ⟨⟨IntermediateField.AdjoinSimple.gen k x, transcendental_gen hx, ?_⟩⟩
  rw [adjoin_gen_eq_top]
  exact FiniteDimensional.of_finrank_pos (by rw [IntermediateField.finrank_top]; exact one_pos)

/-- `k(x)` has a unique pole `∞` of `x`; it is simple and of degree `1`. -/
theorem exists_infty [PerfectField k] {x : F} (hx : Transcendental k x) :
    haveI := isFunctionField_adjoin hx
    ∃ P₀ : WPlace k k⟮x⟯, P₀.ord (IntermediateField.AdjoinSimple.gen k x) = -1 ∧ P₀.deg = 1 ∧
      ∀ P : WPlace k k⟮x⟯, P.ord (IntermediateField.AdjoinSimple.gen k x) < 0 → P = P₀ := by
  have := isFunctionField_adjoin hx
  set g := IntermediateField.AdjoinSimple.gen k x
  have hsum := Place.sum_ord_mul_deg_poles (k := k) g (transcendental_gen hx)
  rw [adjoin_gen_eq_top, IntermediateField.finrank_top, Nat.cast_one] at hsum
  set S := (Place.finite_setOf_ord_neg (k := k) g).toFinset
  have hmem : ∀ P : WPlace k k⟮x⟯, P ∈ S ↔ P.ord g < 0 := fun P ↦ by simp [S]
  have hterm : ∀ P ∈ S, 1 ≤ -P.ord g * (P.deg : ℤ) := fun P hP ↦ by
    have h1 : 0 < -P.ord g := by have := (hmem P).mp hP; omega
    have h2 : (0 : ℤ) < P.deg := by exact_mod_cast P.deg_pos
    nlinarith
  have hcard : S.card • (1 : ℤ) ≤ 1 := hsum ▸ Finset.card_nsmul_le_sum S _ 1 hterm
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨P₀, hP₀⟩ := hne
  have hS : S = {P₀} := by
    rw [nsmul_eq_mul, mul_one] at hcard
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hP₀, fun P hP ↦
      Finset.card_le_one.mp (by exact_mod_cast hcard) P hP P₀ hP₀⟩
  rw [hS, Finset.sum_singleton] at hsum
  have h1 : 0 < -P₀.ord g := by have := (hmem P₀).mp hP₀; omega
  have h2 : (0 : ℤ) < P₀.deg := by exact_mod_cast P₀.deg_pos
  have hd : (P₀.deg : ℤ) = 1 := Int.eq_one_of_mul_eq_one_left h2.le hsum
  have ho : -P₀.ord g = 1 := Int.eq_one_of_mul_eq_one_right h1.le hsum
  refine ⟨P₀, by omega, by exact_mod_cast hd, fun P hP ↦ ?_⟩
  have := (hmem P).mpr hP
  rw [hS] at this
  exact Finset.mem_singleton.mp this

/-- Over an algebraically closed field, a function field in the sense of `WeilCurves` is a
curve function field. -/
private theorem isCurveFunctionField_of_wc [IsAlgClosed k] {K : Type} [Field K] [Algebra k K]
    [IsFunctionField k K] (hfg : (⊤ : IntermediateField k K).FG) : IsCurveFunctionField k K where
  fg := hfg
  trdeg_eq_one := WeilCurves.FunctionField.trdeg_eq_one k K
  algClosed z hz := by
    have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮z⟯
    have hz' : z ∈ (⊥ : IntermediateField k K) := h ▸ IntermediateField.mem_adjoin_simple_self k z
    exact IntermediateField.mem_bot.mp hz'

/-- `k(x)` has genus `0`. -/
theorem genus_adjoin_eq_zero [IsAlgClosed k] {x : F} (hx : Transcendental k x) :
    haveI := isFunctionField_adjoin hx
    WeilCurves.FunctionField.genus k k⟮x⟯ = 0 := by
  have := isFunctionField_adjoin hx
  set g := IntermediateField.AdjoinSimple.gen k x
  have hK : IsCurveFunctionField k k⟮x⟯ := isCurveFunctionField_of_wc
    ⟨{g}, by rw [Finset.coe_singleton]; exact adjoin_gen_eq_top x⟩
  obtain ⟨P₀, hord, hdeg, huniq⟩ := exists_infty hx
  have hQ : (Place.ofWC P₀).IsRational := by
    rw [Place.IsRational, Place.degree_eq_deg_toWC, Place.toWC_ofWC, hdeg]
  have h0 := genus_eq_zero_of_single_simple_pole hK hQ (u := g) (by rw [Place.ord_ofWC, hord])
    fun R hR ↦ by
      rw [← Place.ord_toWC]
      by_contra hneg
      exact hR (by rw [← huniq R.toWC (not_le.mp hneg), Place.ofWC_toWC])
  have := genus_eq hK
  rw [h0] at this
  exact_mod_cast this.symm

end Rational

/-! ### The Artin–Schreier extension `F / k(x)` -/

section Extension

open IntermediateField

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- The Artin–Schreier polynomial `X^p − X − P(x)` over `k(x)`. -/
def asPoly (x : F) (p : ℕ) (Q : k[X]) : k⟮x⟯[X] :=
  X ^ p - X - C (aeval (AdjoinSimple.gen k x) Q)

theorem algebraMap_aeval_gen (x : F) (Q : k[X]) :
    algebraMap k⟮x⟯ F (aeval (AdjoinSimple.gen k x) Q) = aeval x Q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

variable {p : ℕ} {x y : F} {Q : k[X]}

theorem aeval_asPoly (hxy : y ^ p - y = aeval x Q) : aeval y (asPoly x p Q) = 0 := by
  simp only [asPoly, map_sub, map_pow, aeval_X, aeval_C, algebraMap_aeval_gen, hxy, sub_self]

theorem monic_asPoly [hp : Fact p.Prime] : (asPoly x p Q).Monic := by
  rw [asPoly, sub_sub]
  refine monic_X_pow_sub ?_
  calc degree (X + C (aeval (AdjoinSimple.gen k x) Q)) ≤ 1 := by
        exact (degree_X_add_C _).le
    _ < p := by exact_mod_cast hp.out.one_lt

theorem natDegree_asPoly [hp : Fact p.Prime] : (asPoly x p Q).natDegree = p := by
  rw [asPoly, sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow, natDegree_X_add_C]
  exact hp.out.one_lt

theorem derivative_asPoly [CharP k p] : derivative (asPoly x p Q) = -1 := by
  have : CharP k⟮x⟯ p := charP_of_injective_algebraMap (algebraMap k k⟮x⟯).injective p
  simp [asPoly, derivative_X_pow, CharP.cast_eq_zero]

theorem separable_asPoly [CharP k p] : (asPoly x p Q).Separable := by
  rw [separable_def, derivative_asPoly]
  exact isCoprime_one_right.neg_right

theorem isIntegral_of_asPoly [Fact p.Prime] (hxy : y ^ p - y = aeval x Q) : IsIntegral k⟮x⟯ y :=
  ⟨asPoly x p Q, monic_asPoly, by rw [← aeval_def]; exact aeval_asPoly hxy⟩

theorem adjoin_eq_top_of_adjoin [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have h : k⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_adjoin_left, ← Set.insert_eq, hgen]
  rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (isIntegral_of_asPoly hxy).isAlgebraic, h,
    top_toSubalgebra]

end Extension

end SectionConjecture.ArtinSchreierGenus
