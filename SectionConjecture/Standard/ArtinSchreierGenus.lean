import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Ported.WeilCurves.Hurwitz.Main
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# The genus of an Artin–Schreier curve

Let `k` be algebraically closed of characteristic `p`, and `F = k(x, y)` with `x` transcendental
over `k` and `y^p − y = P(x)`, where `P ∈ k[X]` has degree `d` prime to `p`. Then
`2 g(F) = (p − 1)(d − 1)` (`two_mul_genus`; H. Stichtenoth, *Algebraic Function Fields and
Codes*, 2nd ed., Proposition 3.7.8). This proves the goal
`SectionConjecture.Standard.two_mul_genus_artinSchreier` (#962).

## Proof

We work with the places, differents and genus of `WeilCurves` (`SectionConjecture/Ported/`), over
`K = k(x) ⊆ F`.

* `K` has a unique pole `∞` of `x`, which is simple of degree `1` (`exists_infty`), so `K` has
  genus `0` (`genus_adjoin_eq_zero`).
* At a place `Q` of `F` over `∞`, `ord_Q x = −e` and `p · ord_Q y = −e d`. Since `p ∤ d`, `p`
  divides `e`; the fundamental inequality then gives `[F : K] = e = p` and a unique place `Q₀`
  over `∞`, of degree `1`, with `ord_{Q₀} y = −d` (`infty_analysis`). The minimal polynomial of
  `y` is `X^p − X − P(x)`, whose derivative is `−1`, so `F / K` is separable (`isSeparable`).
* At a finite place, `y` is integral and `f′(y) = −1`, so `d(Q|P) = 0`
  (`diffExp_eq_zero_of_mem`).
* At `∞`, `d(Q₀|∞) = (p − 1)(d + 1)`, computed from the trace dual basis of `1, y, …, y^{p−1}`
  (`diffExp_infty`).
* Riemann–Hurwitz (`WeilCurves.FunctionField.riemannHurwitz`) gives
  `2 g(F) − 2 = −2p + (p − 1)(d + 1)` (`two_mul_genus_eq`). The genus of `WeilCurves` is
  TauCeti's genus by `SectionConjecture.genus_eq` and `SectionConjecture.genus_eq_tauCeti`.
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

theorem adjoin_simple_eq_top (hgen : IntermediateField.adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ := by
  rw [← restrictScalars_eq_top_iff (K := k), adjoin_adjoin_left, ← Set.insert_eq, hgen]

theorem adjoin_eq_top_of_adjoin [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
  have h := adjoin_simple_eq_top hgen
  rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (isIntegral_of_asPoly hxy).isAlgebraic, h,
    top_toSubalgebra]

theorem finrank_eq_natDegree_minpoly [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) : finrank k⟮x⟯ F = (minpoly k⟮x⟯ y).natDegree :=
  (PowerBasis.ofAdjoinEqTop (isIntegral_of_asPoly hxy) (adjoin_eq_top_of_adjoin hgen hxy)).finrank

theorem finrank_le [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) : finrank k⟮x⟯ F ≤ p := by
  rw [finrank_eq_natDegree_minpoly hgen hxy, ← natDegree_asPoly (x := x) (p := p) (Q := Q)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ (aeval_asPoly hxy)) monic_asPoly.ne_zero

theorem minpoly_eq [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) (hfin : finrank k⟮x⟯ F = p) :
    minpoly k⟮x⟯ y = asPoly x p Q := by
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral_of_asPoly hxy))
    monic_asPoly (minpoly.dvd _ _ (aeval_asPoly hxy)) ?_).symm
  rw [natDegree_asPoly, ← finrank_eq_natDegree_minpoly hgen hxy, hfin]

theorem isSeparable [Fact p.Prime] [CharP k p] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    (hxy : y ^ p - y = aeval x Q) : Algebra.IsSeparable k⟮x⟯ F := by
  have hsep : IsSeparable k⟮x⟯ y :=
    separable_asPoly.of_dvd (minpoly.dvd _ _ (aeval_asPoly hxy))
  have := (isSeparable_adjoin_simple_iff_isSeparable k⟮x⟯ F).mpr hsep
  have htop := adjoin_simple_eq_top hgen
  exact ⟨fun z ↦ isSeparable_of_mem_isSeparable k⟮x⟯ F (L := k⟮x⟯⟮y⟯) (by rw [htop]; exact mem_top)⟩

/-! ### The place at infinity -/

variable [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k k⟮x⟯] [FiniteDimensional k⟮x⟯ F]

/-- **Total ramification at `∞`.** Over the pole `∞` of `x` there is a unique place `Q₀` of `F`; it
is totally ramified, of degree `1`, and `ord_{Q₀} y = −d`. -/
theorem infty_analysis [hp : Fact p.Prime] (hx : Transcendental k x) {f : k[X]}
    (hd : ¬ p ∣ f.natDegree) (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F ≤ p)
    {P₀ : WPlace k k⟮x⟯} (hP₀ : P₀.ord (AdjoinSimple.gen k x) = -1) (hdeg : P₀.deg = 1) :
    finrank k⟮x⟯ F = p ∧ ∃ Q₀ : WPlace k F, Q₀.restrict (K := k⟮x⟯) = P₀ ∧
      (∀ Q : WPlace k F, Q.restrict (K := k⟮x⟯) = P₀ → Q = Q₀) ∧
      Q₀.ord y = -(f.natDegree : ℤ) ∧ Q₀.deg = 1 ∧
      ∀ c : k⟮x⟯, Q₀.ord (algebraMap k⟮x⟯ F c) = p * P₀.ord c := by
  classical
  set g := AdjoinSimple.gen k x
  set d := f.natDegree with hd_def
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hf0 : f ≠ 0 := fun h ↦ hd0 (by rw [hd_def, h, natDegree_zero])
  have hπ : P₀.ord g⁻¹ = 1 := by rw [P₀.ord_inv, hP₀]; norm_num
  have hpos : 0 < finrank k⟮x⟯ F := finrank_pos
  have hp2 := hp.out.two_le
  have key : ∀ Q : WPlace k F, Q.restrict (K := k⟮x⟯) = P₀ →
      (p : ℤ) ≤ Q.ord (algebraMap k⟮x⟯ F g⁻¹) ∧
      (p : ℤ) * Q.ord y = -(Q.ord (algebraMap k⟮x⟯ F g⁻¹) * d) := by
    intro Q hQ
    have hπQ : (Q.restrict (K := k⟮x⟯)).ord g⁻¹ = 1 := hQ ▸ hπ
    set e := Q.ord (algebraMap k⟮x⟯ F g⁻¹)
    have he : 0 < e := Q.ord_algebraMap_uniformizer_pos hπQ
    have hxo : Q.ord x = -e := by
      have := Q.ord_algebraMap_eq hπQ g
      rw [AdjoinSimple.algebraMap_gen, hQ, hP₀] at this
      rw [this]; ring
    have hPo : Q.ord (aeval x f) = -(e * d) := ord_aeval_of_ord_neg Q he hxo hf0
    have hne : aeval x f ≠ 0 := fun h ↦ hx ⟨f, hf0, h⟩
    have hy0 : y ≠ 0 := by
      rintro rfl; apply hne; rw [← hxy, zero_pow hp.out.ne_zero, sub_zero]
    have hed : 0 < e * d := mul_pos he (by exact_mod_cast Nat.pos_of_ne_zero hd0)
    have hyneg : Q.ord y < 0 := by
      by_contra h
      push Not at h
      have hmem : y ^ p - y ∈ Q.1 :=
        Q.1.sub_mem (Q.1.pow_mem (Q.mem_of_ord_nonneg h) _) (Q.mem_of_ord_nonneg h)
      have := Q.ord_nonneg_of_mem hmem
      rw [hxy, hPo] at this
      linarith
    have hsum : Q.ord (y ^ p - y) = p * Q.ord y := by
      have hlt : Q.ord (y ^ p) < Q.ord (-y) := by
        rw [Q.ord_neg, Q.ord_pow]
        have : (2 : ℤ) ≤ p := by exact_mod_cast hp2
        nlinarith
      rw [sub_eq_add_neg, Q.ord_add_eq_of_lt (pow_ne_zero _ hy0) (neg_ne_zero.mpr hy0) hlt,
        Q.ord_pow]
    rw [hxy, hPo] at hsum
    refine ⟨?_, hsum.symm⟩
    have hdvd : (p : ℤ) ∣ e * d := ⟨-Q.ord y, by linarith⟩
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hprime.dvd_or_dvd hdvd with h | h
    · exact Int.le_of_dvd he h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hd
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : WPlace k F, Q₀.restrict (K := k⟮x⟯) = P₀ := by
    have h := deg_conormOf_single (L := F) P₀
    by_contra hno
    push Not at hno
    have h0 : conormOf F (Finsupp.single P₀ 1) = 0 := by
      refine Finsupp.ext fun Q ↦ ?_
      simp [conormOf_apply, (hno Q).symm]
    rw [h0, Divisor.deg_zero, hdeg, Nat.cast_one, mul_one] at h
    have : (0 : ℤ) < finrank k⟮x⟯ F := by exact_mod_cast hpos
    linarith
  have hdegpos : ∀ Q : WPlace k F, (1 : ℤ) ≤ Q.deg := fun Q ↦ by exact_mod_cast Q.deg_pos
  obtain ⟨he₀, hy₀⟩ := key Q₀ hQ₀
  have hle := WeilCurves.FunctionField.Place.sum_le_finrank_mul_deg (L := F) P₀ hπ {Q₀}
    (by simp [hQ₀])
  rw [Finset.sum_singleton, hdeg, Nat.cast_one, mul_one] at hle
  have hfin' : (finrank k⟮x⟯ F : ℤ) ≤ p := by exact_mod_cast hfin
  have hd₀ := hdegpos Q₀
  set e₀ := Q₀.ord (algebraMap k⟮x⟯ F g⁻¹)
  have hn : (finrank k⟮x⟯ F : ℤ) = p := by nlinarith
  have he : e₀ = p := by nlinarith
  have hdQ : (Q₀.deg : ℤ) = 1 := by
    rw [he, hn] at hle
    have : (p : ℤ) * Q₀.deg ≤ p * 1 := by linarith
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have := le_of_mul_le_mul_left this hp0
    omega
  refine ⟨by exact_mod_cast hn, Q₀, hQ₀, fun Q hQ ↦ ?_, ?_, by exact_mod_cast hdQ, fun c ↦ ?_⟩
  · by_contra hne
    have hle2 := WeilCurves.FunctionField.Place.sum_le_finrank_mul_deg (L := F) P₀ hπ {Q₀, Q} (by
      intro Q' hQ'
      rcases Finset.mem_insert.mp hQ' with rfl | h
      · exact hQ₀
      · rw [Finset.mem_singleton.mp h]; exact hQ)
    rw [Finset.sum_pair (Ne.symm hne), hdeg, Nat.cast_one, mul_one, hn, hdQ] at hle2
    have h1 := (key Q hQ).1
    have h2 := hdegpos Q
    change e₀ * 1 + _ ≤ _ at hle2
    nlinarith
  · rw [he] at hy₀
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact mul_left_cancel₀ hp0 (by rw [hy₀]; ring)
  · have hπQ : (Q₀.restrict (K := k⟮x⟯)).ord g⁻¹ = 1 := hQ₀ ▸ hπ
    rw [Q₀.ord_algebraMap_eq hπQ c, hQ₀]
    change e₀ * _ = _
    rw [he]

/-! ### The finite places -/

omit [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k k⟮x⟯] [FiniteDimensional k⟮x⟯ F] in
theorem aeval_gen_mem [PerfectField k] (P : WPlace k k⟮x⟯) (hg : AdjoinSimple.gen k x ∈ P.1)
    (f : k[X]) : aeval (AdjoinSimple.gen k x) f ∈ P.1 := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  exact mul_mem (P.algebraMap_mem _) (pow_mem hg i)

/-- **Away from `∞` the extension is unramified**: `y` is integral at a finite place and
`f′(y) = −1`, so Dedekind's bound gives `d(Q|P) = 0`. -/
theorem diffExp_eq_zero_of_mem [Fact p.Prime] [CharP k p] [Algebra.IsSeparable k⟮x⟯ F]
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]} (hxy : y ^ p - y = aeval x f)
    (hfin : finrank k⟮x⟯ F = p) (Q : WPlace k F)
    (hQ : AdjoinSimple.gen k x ∈ (Q.restrict (K := k⟮x⟯)).1) : diffExp k⟮x⟯ Q = 0 := by
  set P := Q.restrict (K := k⟮x⟯)
  have hmin := minpoly_eq hgen hxy hfin
  have ha := aeval_gen_mem P hQ f
  have hint : y ∈ intClo F P := isIntegral_of_coeff_mem fun i ↦ by
    rw [hmin]
    simp only [asPoly, coeff_sub, coeff_X_pow, coeff_X, coeff_C]
    refine sub_mem (sub_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact one_mem _ | exact zero_mem _ | exact ha
  have hle := diffExp_le_ord_derivative hint (adjoin_eq_top_of_adjoin hgen hxy) (Q := Q) rfl
  rw [hmin, derivative_asPoly, map_neg, map_one, Q.ord_neg, Q.ord_one] at hle
  have := diffExp_nonneg (K := k⟮x⟯) Q
  omega

/-! ### The dual basis -/

omit [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k k⟮x⟯] [FiniteDimensional k⟮x⟯ F] in
theorem minpolyDiv_eq [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]}
    (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F = p) :
    minpolyDiv k⟮x⟯ y = ∑ j ∈ Finset.range p, C (y ^ (p - 1 - j)) * X ^ j - 1 := by
  have hspec := minpolyDiv_spec k⟮x⟯ y
  rw [minpoly_eq hgen hxy hfin] at hspec
  refine mul_right_cancel₀ (X_sub_C_ne_zero y) (hspec.trans ?_)
  have hgeom := (Commute.all (X : F[X]) (C y)).geom_sum₂_mul p
  have hsum : ∑ j ∈ Finset.range p, C (y ^ (p - 1 - j)) * X ^ j =
      ∑ i ∈ Finset.range p, X ^ i * C y ^ (p - 1 - i) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [C_pow, mul_comm]
  rw [sub_mul, hsum, hgeom, asPoly, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
    map_X, map_C, algebraMap_aeval_gen, ← hxy, C_sub, C_pow]
  ring

omit [IsAlgClosed k] [IsFunctionField k F] [IsFunctionField k k⟮x⟯] [FiniteDimensional k⟮x⟯ F] in
theorem coeff_minpolyDiv [Fact p.Prime] (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    {f : k[X]} (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F = p) {i : ℕ} (hi : i < p) :
    (minpolyDiv k⟮x⟯ y).coeff i = y ^ (p - 1 - i) - if i = 0 then 1 else 0 := by
  rw [minpolyDiv_eq hgen hxy hfin, coeff_sub, finsetSum_coeff, coeff_one]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [hi]

/-! ### The different exponent at `∞` -/

/-- **The different exponent at `∞`** (Stichtenoth, Proposition 3.7.8 (d)):
`d(Q₀|∞) = (p − 1)(d + 1)`. We compute the generator of the complementary module `C_∞` through
the trace dual basis `δ_i` of `1, y, …, y^{p−1}`. Here `δ_0 = 1 − y^{p−1}` and `δ_i = −y^{p−1−i}`
for `i ≥ 1`, so `ord δ_i = −(p − 1 − i) d`.
* An element `u = ∑ c_i y^i` of `O'_∞` has `p ord c_i ≥ i d` for all `i`, because the orders
  `p ord c_i − i d` of its terms are distinct mod `p`. For `j₀ d ≡ 1 mod p` this puts
  `x^{a} δ_{j₀} ∈ C_∞` with `a = ⌈j₀ d / p⌉`, an element of order `−(p − 1)(d + 1)`.
* Conversely, `z = ∑ Tr(z y^j) δ_j ∈ C_∞` has `ord Tr(z y^j) ≥ −⌈j d / p⌉`, since
  `x^{−⌈j d/p⌉} y^j ∈ O'_∞`. So every term of `z` has order at least `−(p − 1)(d + 1)`. -/
theorem diffExp_infty [hp : Fact p.Prime] [CharP k p] [Algebra.IsSeparable k⟮x⟯ F]
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]}
    (hd : ¬ p ∣ f.natDegree) (hxy : y ^ p - y = aeval x f) (hfin : finrank k⟮x⟯ F = p)
    {P₀ : WPlace k k⟮x⟯} (hP₀ : P₀.ord (AdjoinSimple.gen k x) = -1) {Q₀ : WPlace k F}
    (hQ₀ : Q₀.restrict (K := k⟮x⟯) = P₀)
    (huniq : ∀ Q : WPlace k F, Q.restrict (K := k⟮x⟯) = P₀ → Q = Q₀)
    (hy : Q₀.ord y = -(f.natDegree : ℤ))
    (hc : ∀ c : k⟮x⟯, Q₀.ord (algebraMap k⟮x⟯ F c) = p * P₀.ord c) :
    diffExp k⟮x⟯ Q₀ = ((p : ℤ) - 1) * (f.natDegree + 1) := by
  classical
  set g := AdjoinSimple.gen k x
  set d := f.natDegree with hd_def
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero p)
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0 : ℤ) < p := by omega
  have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
  have hg0 : g ≠ 0 := by rintro h; rw [h, P₀.ord_zero] at hP₀; omega
  have hy0 : y ≠ 0 := by rintro rfl; rw [Q₀.ord_zero] at hy; omega
  have hsmul : ∀ (c : k⟮x⟯) (z : F), c ≠ 0 → z ≠ 0 →
      Q₀.ord (c • z) = p * P₀.ord c + Q₀.ord z := fun c z hc0 hz0 ↦ by
    rw [Algebra.smul_def, Q₀.ord_mul ((_root_.map_ne_zero _).mpr hc0) hz0, hc]
  have hgpow : ∀ n : ℤ, P₀.ord (g ^ n) = -n := fun n ↦ by rw [P₀.ord_zpow, hP₀]; ring
  -- the power basis `1, y, …, y^{p−1}` and its trace dual
  obtain ⟨pb, hpb⟩ : ∃ pb : PowerBasis k⟮x⟯ F, pb.gen = y :=
    ⟨_, PowerBasis.ofAdjoinEqTop_gen (isIntegral_of_asPoly hxy) (adjoin_eq_top_of_adjoin hgen hxy)⟩
  have hdim : pb.dim = p := by rw [← pb.finrank, hfin]
  have hb : ∀ i, pb.basis i = y ^ (i : ℕ) := fun i ↦ by rw [pb.basis_eq_pow, hpb]
  have hδ : ∀ i : Fin pb.dim,
      pb.basis.traceDual i = (if (i : ℕ) = 0 then 1 else 0) - y ^ (p - 1 - i) := by
    intro i
    have hi : (i : ℕ) < p := hdim ▸ i.2
    rw [Module.Basis.traceDual_powerBasis_eq, hpb, coeff_minpolyDiv hgen hxy hfin hi,
      minpoly_eq hgen hxy hfin, derivative_asPoly, map_neg, map_one, div_neg, div_one, neg_sub]
  have hordδ : ∀ i : Fin pb.dim,
      Q₀.ord (pb.basis.traceDual i) = -(((p : ℤ) - 1 - (i : ℕ)) * d) := by
    intro i
    have hi : (i : ℕ) < p := hdim ▸ i.2
    have hcast : ((p - 1 - (i : ℕ) : ℕ) : ℤ) = (p : ℤ) - 1 - (i : ℕ) := by omega
    have hpow : Q₀.ord (y ^ (p - 1 - (i : ℕ))) = -(((p : ℤ) - 1 - (i : ℕ)) * d) := by
      rw [Q₀.ord_pow, hy, hcast]; ring
    rw [hδ]
    split_ifs with h0
    · have hlt : Q₀.ord (-y ^ (p - 1 - (i : ℕ))) < Q₀.ord (1 : F) := by
        rw [Q₀.ord_neg, hpow, Q₀.ord_one, h0]
        push_cast
        nlinarith
      rw [sub_eq_add_neg, add_comm,
        Q₀.ord_add_eq_of_lt (neg_ne_zero.mpr (pow_ne_zero _ hy0)) one_ne_zero hlt, Q₀.ord_neg,
        hpow]
    · rw [zero_sub, Q₀.ord_neg, hpow]
  -- the orders of the terms of `∑ c_i y^i` are distinct
  have hinj : ∀ c : Fin pb.dim → k⟮x⟯, ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ,
      c i • pb.basis i ≠ 0 → c j • pb.basis j ≠ 0 →
      Q₀.ord (c i • pb.basis i) = Q₀.ord (c j • pb.basis j) → i = j := by
    intro c i _ j _ hi hj heq
    have hci : c i ≠ 0 := fun h ↦ hi (by rw [h, zero_smul])
    have hcj : c j ≠ 0 := fun h ↦ hj (by rw [h, zero_smul])
    rw [hsmul _ _ hci (pb.basis.ne_zero i), hsmul _ _ hcj (pb.basis.ne_zero j), hb, hb,
      Q₀.ord_pow, Q₀.ord_pow, hy] at heq
    have hdvd : (p : ℤ) ∣ (((i : ℕ) : ℤ) - (j : ℕ)) * d :=
      ⟨P₀.ord (c i) - P₀.ord (c j), by linear_combination -heq⟩
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hprime.dvd_or_dvd hdvd with h | h
    · have hi' : (i : ℕ) < p := hdim ▸ i.2
      have hj' : (j : ℕ) < p := hdim ▸ j.2
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> omega)
      exact Fin.ext (by omega)
    · exact absurd (Int.natCast_dvd_natCast.mp h) hd
  -- an element of `C_∞` of order `−(p − 1)(d + 1)`
  obtain ⟨j₀, hj₀p, q, hq⟩ : ∃ j₀ : ℕ, j₀ < p ∧ ∃ q : ℕ, j₀ * d = p * q + 1 := by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    have hdz : (d : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    set m := ((d : ZMod p)⁻¹).val * d
    have hmod : m % p = 1 := by
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hdz,
        ZMod.val_one]
    exact ⟨((d : ZMod p)⁻¹).val, ZMod.val_lt _, m / p,
      (Nat.div_add_mod m p).symm.trans (by rw [hmod])⟩
  have hqZ : (j₀ : ℤ) * d = p * q + 1 := by exact_mod_cast hq
  set j₀' : Fin pb.dim := ⟨j₀, by rw [hdim]; exact hj₀p⟩
  set w := algebraMap k⟮x⟯ F (g ^ ((q : ℤ) + 1)) * pb.basis.traceDual j₀'
  have hw0 : w ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hg0)) (pb.basis.traceDual.ne_zero _)
  have hordw : Q₀.ord w = -(((p : ℤ) - 1) * (d + 1)) := by
    rw [Q₀.ord_mul ((_root_.map_ne_zero _).mpr (zpow_ne_zero _ hg0))
      (pb.basis.traceDual.ne_zero _), hc, hgpow, hordδ]
    change _ + -(((p : ℤ) - 1 - j₀) * d) = _
    linear_combination hqZ
  have hwcod : IsCodiff F P₀ w := by
    intro u hu
    set c := pb.basis.repr u
    have htr : Algebra.trace k⟮x⟯ F (pb.basis.traceDual j₀' * u) = c j₀' := by
      conv_lhs => rw [← pb.basis.sum_repr u]
      rw [Finset.mul_sum, map_sum]
      simp_rw [mul_smul_comm, map_smul, Module.Basis.trace_traceDual_mul, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [c]
    rw [mul_assoc, trace_algebraMap_mul, htr]
    by_cases hc0 : c j₀' = 0
    · rw [hc0, mul_zero]; exact zero_mem _
    refine P₀.mem_of_ord_nonneg ?_
    rw [P₀.ord_mul (zpow_ne_zero _ hg0) hc0, hgpow]
    have hterm := ord_sum_le_of_injOn Q₀ Finset.univ (fun i ↦ c i • pb.basis i) (hinj c)
      (Finset.mem_univ j₀') (smul_ne_zero hc0 (pb.basis.ne_zero j₀'))
    rw [pb.basis.sum_repr u, hsmul _ _ hc0 (pb.basis.ne_zero _), hb, Q₀.ord_pow, hy] at hterm
    have h1 := Q₀.ord_nonneg_of_mem (mem_of_mem_intClo hQ₀ hu)
    have h2 : (p : ℤ) * q < p * P₀.ord (c j₀') := by
      have := hterm.2
      change _ ≤ _ + (j₀ : ℤ) * _ at this
      linarith
    have := lt_of_mul_lt_mul_left h2 hp0.le
    omega
  have hup : Q₀.ord (codiffGen F P₀) ≤ -(((p : ℤ) - 1) * (d + 1)) := by
    rcases (isCodiff_iff_ord.mp hwcod) Q₀ hQ₀ with h | h
    · exact absurd h hw0
    · rw [← hordw]; exact h
  -- every element of `C_∞` has order at least `−(p − 1)(d + 1)`
  have hcod : IsCodiff F P₀ (codiffGen F P₀) :=
    isCodiff_iff.mpr ⟨1, (intClo F P₀).one_mem, (mul_one _).symm⟩
  have hlow : -(((p : ℤ) - 1) * (d + 1)) ≤ Q₀.ord (codiffGen F P₀) := by
    have hle := le_ord_sum Q₀ Finset.univ
      (fun j ↦ pb.basis.traceDual.repr (codiffGen F P₀) j • pb.basis.traceDual j)
      (-(((p : ℤ) - 1) * (d + 1))) fun j _ ↦ by
        set t := pb.basis.traceDual.repr (codiffGen F P₀) j
        by_cases ht : t = 0
        · left; rw [ht, zero_smul]
        right
        obtain ⟨b, r, hr, hbr⟩ : ∃ b r : ℕ, r < p ∧ (j : ℕ) * d + (p - 1) = p * b + r :=
          ⟨_, _, Nat.mod_lt _ hp.out.pos, (Nat.div_add_mod _ _).symm⟩
        have hbrZ : ((j : ℕ) : ℤ) * d + ((p : ℤ) - 1) = p * b + r := by
          have h := congrArg (fun n : ℕ ↦ (n : ℤ)) hbr
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le,
            Nat.cast_one] at h
          exact h
        have hr' : (r : ℤ) ≤ p - 1 := by omega
        set v := algebraMap k⟮x⟯ F (g ^ (-(b : ℤ))) * y ^ (j : ℕ)
        have hgb : algebraMap k⟮x⟯ F (g ^ (-(b : ℤ))) ≠ 0 :=
          (_root_.map_ne_zero _).mpr (zpow_ne_zero _ hg0)
        have hvord : Q₀.ord v = p * b - (j : ℕ) * d := by
          rw [Q₀.ord_mul hgb (pow_ne_zero _ hy0), hc, hgpow, Q₀.ord_pow, hy]; ring
        have hvmem : v ∈ intClo F P₀ := mem_intClo_iff.mpr fun Q hQ ↦ by
          rw [huniq Q hQ]
          refine Q₀.mem_of_ord_nonneg ?_
          rw [hvord]
          have : (0 : ℤ) ≤ r := by positivity
          linarith
        have htr := hcod v hvmem
        rw [mul_left_comm, trace_algebraMap_mul] at htr
        have htv : t = Algebra.trace k⟮x⟯ F (codiffGen F P₀ * y ^ (j : ℕ)) := by
          change pb.basis.traceDual.repr _ j = _
          rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, hb]
        rw [← htv] at htr
        have hge := P₀.ord_nonneg_of_mem htr
        rw [P₀.ord_mul (zpow_ne_zero _ hg0) ht, hgpow, neg_neg] at hge
        rw [hsmul _ _ ht (pb.basis.traceDual.ne_zero j), hordδ]
        have : (p : ℤ) * (-(b : ℤ)) ≤ p * P₀.ord t :=
          mul_le_mul_of_nonneg_left (by linarith) hp0.le
        linarith
    rw [pb.basis.traceDual.sum_repr] at hle
    exact hle.resolve_left codiffGen_ne_zero
  rw [diffExp, hQ₀]
  linarith

/-! ### The genus -/

/-- **The genus of an Artin–Schreier curve**, in the genus of `WeilCurves`:
`2 g(F) = (p − 1)(d − 1)`. Riemann–Hurwitz for `F / k(x)` reads
`2 g(F) − 2 = p (0 − 2) + (p − 1)(d + 1)`. -/
theorem two_mul_genus_eq [hp : Fact p.Prime] [CharP k p] (hx : Transcendental k x)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) {f : k[X]} (hd : ¬ p ∣ f.natDegree)
    (hxy : y ^ p - y = aeval x f) :
    2 * WeilCurves.FunctionField.genus k F = ((p : ℤ) - 1) * (f.natDegree - 1) := by
  classical
  obtain ⟨P₀, hP₀, hdeg, huP⟩ := exists_infty hx
  obtain ⟨hn, Q₀, hQ₀, huQ, hy, hdegQ, hc⟩ :=
    infty_analysis hx hd hxy (finrank_le hgen hxy) hP₀ hdeg
  have := isSeparable hgen hxy
  have hdiff : different k k⟮x⟯ F =
      Finsupp.single Q₀ (((p : ℤ) - 1) * (f.natDegree + 1)) := by
    refine Finsupp.ext fun Q ↦ ?_
    rw [different_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact diffExp_infty hgen hd hxy hn hP₀ hQ₀ huQ hy hc
    · by_cases hg : AdjoinSimple.gen k x ∈ (Q.restrict (K := k⟮x⟯)).1
      · exact diffExp_eq_zero_of_mem hgen hxy hn Q hg
      · exact absurd (huQ Q (huP _ ((Q.restrict (K := k⟮x⟯)).ord_neg_iff.mpr hg))).symm h
  have hRH := riemannHurwitz (k := k) (K := k⟮x⟯) (L := F)
  rw [hdiff, Divisor.deg_single, hdegQ, genus_adjoin_eq_zero hx, hn] at hRH
  push_cast at hRH
  linear_combination hRH

end Extension

/-! ### The genus of TauCeti -/

section TauCeti

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

/-- Over an algebraically closed field, a function field in the sense of TauCeti is a curve
function field. (Copied from `SectionConjecture.KummerGenus.isCurveFunctionField`, PR #969.) -/
private theorem isCurveFunctionField_of_tauCeti (hF : TauCeti.IsFunctionField k F) :
    IsCurveFunctionField k F where
  fg := by
    have := hF.essFiniteType
    exact IntermediateField.fg_top k F
  trdeg_eq_one := hF.trdeg_eq_one
  algClosed z hz := by
    have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    have h := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic k⟮z⟯
    have hz' : z ∈ (⊥ : IntermediateField k F) := h ▸ IntermediateField.mem_adjoin_simple_self k z
    exact IntermediateField.mem_bot.mp hz'

/-- **The genus of an Artin–Schreier curve** (Stichtenoth, Proposition 3.7.8 (f)): for `k`
algebraically closed of characteristic `p` and `F = k(x, y)` with `x` transcendental and
`y^p − y = P(x)`, `deg P` prime to `p`, `2 g(F) = (p − 1)(deg P − 1)`. -/
theorem two_mul_genus {p : ℕ} [Fact p.Prime] [CharP k p] (hF : TauCeti.IsFunctionField k F)
    {x y : F} (hx : Transcendental k x) (hgen : IntermediateField.adjoin k {x, y} = ⊤)
    {P : k[X]} (hP : ¬ p ∣ P.natDegree) (hxy : y ^ p - y = Polynomial.aeval x P) :
    2 * TauCeti.genus k F = (p - 1) * (P.natDegree - 1) := by
  have hF' := isCurveFunctionField_of_tauCeti hF
  have := hF'.isFunctionField
  have := isFunctionField_adjoin hx
  have : FiniteDimensional k⟮x⟯ F := finiteDimensional_adjoin hx
  have h := two_mul_genus_eq hx hgen hP hxy
  rw [← genus_eq hF', genus_eq_tauCeti] at h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hd1 : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hP (h0 ▸ dvd_zero p)
  zify [hp1, hd1]
  exact h

end TauCeti

end SectionConjecture.ArtinSchreierGenus
