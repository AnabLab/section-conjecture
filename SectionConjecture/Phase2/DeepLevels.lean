import Mathlib.NumberTheory.Real.Irrational
import SectionConjecture.Foundations.RankOneValuation
import SectionConjecture.Ported.WeilCurves.FunctionField.Degree
import SectionConjecture.Ported.WeilCurves.FunctionField.Riemann

/-!
# Deep levels of a function near its zeros

Let `K` be the function field of a curve over an algebraically closed field `C` with a
rank-one valuation ring `O`, and let `t ∈ K` be nonconstant. We consider the valuations of
`K` that extend the one of `C`: the points of the analytic curve outside the closed points.
In §4 of *The p-adic section conjecture* (6 October 2026), `lem:etale-collars`, one uses
small disks around the zeros of `t`. We prove what is needed about them without analytic
geometry.

* For each zero `P` of `t` there is a function `u` whose only zero is `P`
  (`exists_ord_pos_unique`).
* A valuation with `v(t)` large is close to a zero `P` of `t`: a prescribed function
  vanishing at `P` has value less than one (`exists_nonunits_lt_one_of_deep`). So the level
  of `t` translates into a level of `u`, by the orders of the two functions at `P`.
* A deep irrational level of `u` consists of a single point (`exists_depth_level_unique`).
-/

namespace SectionConjecture.Phase2.DeepLevels

open WeilCurves.FunctionField WeilCurves.FunctionField.Divisor
open scoped IntermediateField Polynomial

variable {C K : Type} [Field C] [Field K] [Algebra C K]

/-- A nonunit of a valuation ring has value less than one. -/
theorem lt_one_of_mem_nonunits {V : ValuationSubring K} {a : K} (h : a ∈ V.nonunits) :
    V.valuation a < 1 := h

/-- An element of value one modulo the maximal ideal has value one. -/
theorem val_eq_one_of_sub_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {a : K} (h : v (a - 1) < 1) : v a = 1 := by
  have := v.map_add_eq_of_lt_right (x := a - 1) (y := 1) (by rwa [map_one])
  rwa [sub_add_cancel, map_one] at this

section Places

variable [IsAlgClosed C] [IsFunctionField C K]

/-- Modulo the maximal ideal of a place, each integral element is a constant. -/
theorem exists_sub_mem_nonunits (P : Place C K) {a : K} (ha : a ∈ P.1) :
    ∃ c : C, a - algebraMap C K c ∈ P.1.nonunits := by
  obtain ⟨c, hc⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C)
    (K := P.ResidueField) |>.2 (P.residue ⟨a, ha⟩)
  refine ⟨c, ?_⟩
  have h : (⟨a, ha⟩ - P.baseHom c : P.1) ∈ IsLocalRing.maximalIdeal P.1 := by
    rw [← P.residue_eq_zero_iff, map_sub, ← hc, P.algebraMap_residueField, sub_self]
  exact (ValuationSubring.coe_mem_nonunits_iff).mpr h

/-- Over an algebraically closed field of constants every place has degree one. -/
theorem deg_eq_one (P : Place C K) : P.deg = 1 := by
  have h := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := C) (K := P.ResidueField)
  exact (LinearEquiv.ofBijective (Algebra.linearMap C P.ResidueField) h).finrank_eq.symm.trans
    (Module.finrank_self C)

/-- A nonzero element of the maximal ideal of a place has positive order there. -/
theorem ord_pos_of_mem_nonunits {P : Place C K} {a : K} (ha : a ∈ P.1.nonunits) (h0 : a ≠ 0) :
    0 < P.ord a := P.ord_pos_iff.mpr ⟨h0, ha⟩

/-- An element congruent to one at a place is nonzero, of order zero there. -/
theorem ord_eq_zero_of_sub_one {P : Place C K} {a : K} (ha : a - 1 ∈ P.1.nonunits) :
    a ≠ 0 ∧ P.ord a = 0 := by
  have h1 : P.1.valuation (a - 1) < 1 := lt_one_of_mem_nonunits ha
  have h2 : P.1.valuation a = 1 := val_eq_one_of_sub_one _ h1
  have h0 : a ≠ 0 := by rintro rfl; simp at h2
  refine ⟨h0, (P.ord_eq_zero_iff h0).mpr ⟨?_, ?_⟩⟩
  · rw [← P.1.valuation_le_one_iff, h2]
  · rw [← P.1.valuation_le_one_iff, map_inv₀, h2, inv_one]

/-- By Riemann's inequality there is a function whose only zero is a given place. -/
theorem exists_ord_pos_unique (P : Place C K) :
    ∃ u : K, Transcendental C u ∧ 0 < P.ord u ∧ ∀ Q : Place C K, 0 < Q.ord u → Q = P := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : ℕ, riemannConst C K + 2 ≤ m := ⟨_, Int.self_le_toNat _⟩
  have hr := riemann_inequality (Finsupp.single P (m : ℤ) : Divisor C K)
  rw [deg_single, deg_eq_one] at hr
  have hell : 2 ≤ ell (Finsupp.single P (m : ℤ) : Divisor C K) := by
    push_cast at hr; omega
  obtain ⟨f, hfL, hf⟩ : ∃ f ∈ L (Finsupp.single P (m : ℤ) : Divisor C K), Transcendental C f := by
    by_contra! hcon
    have hle : L (Finsupp.single P (m : ℤ) : Divisor C K) ≤ (1 : Submodule C K) := by
      intro f hf
      have ha : IsAlgebraic C f := not_not.mp (hcon f hf)
      obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one C f
        (IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible ha.isIntegral))
      exact Submodule.mem_one.mpr ⟨c, hc⟩
    have h1 : Module.finrank C (1 : Submodule C K) ≤ 1 := by
      rw [Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
    have h2 : ell (Finsupp.single P (m : ℤ) : Divisor C K) ≤
        Module.finrank C (1 : Submodule C K) := by
      have : FiniteDimensional C (1 : Submodule C K) := by
        rw [Submodule.one_eq_span]; infer_instance
      exact Submodule.finrank_mono hle
    omega
  have hf0 := ne_zero_of_transcendental hf
  have hord := (mem_L.mp hfL).resolve_left hf0
  have hpole (Q : Place C K) (hQ : Q.ord f < 0) : Q = P := by
    by_contra hne
    have := hord Q
    rw [Finsupp.single_eq_of_ne hne] at this
    omega
  obtain ⟨Q, hQ⟩ := Place.exists_ord_neg hf
  obtain rfl := hpole Q hQ
  refine ⟨f⁻¹, transcendental_inv hf, by rw [Place.ord_inv]; omega, fun R hR ↦ hpole R ?_⟩
  rw [Place.ord_inv] at hR
  omega

/-- A function regular at `P` is a quotient of functions in the chart ring of `t`, with
denominator congruent to one at `P`. -/
theorem exists_denominator {t : K} (ht : Transcendental C t) (P : Place C K) (htP : t ∈ P.1)
    {h : K} (hh : h ∈ P.1) :
    ∃ d ∈ chartRing C t, d * h ∈ chartRing C t ∧ d - 1 ∈ P.1.nonunits := by
  have : Fact (Transcendental C t) := ⟨ht⟩
  obtain ⟨P', rfl⟩ : ∃ v, Place.ofChart t v = P := ⟨P.toChart t htP, Place.ofChart_toChart t P htP⟩
  set P := Place.ofChart t P'
  have hx := hh
  obtain ⟨a, s, hs, hxas⟩ := hx
  have hsP : (s : K) ∉ P.1.nonunits := by
    rw [← P.mem_toChart_iff t htP, Place.toChart_ofChart]
    exact hs
  have hsm : (s : K) ∈ P.1 := P.algebraMap_chartRing_mem t htP s
  have hs0 : (s : K) ≠ 0 := by
    intro h0
    apply hsP
    rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one
  obtain ⟨c, hc⟩ := exists_sub_mem_nonunits P hsm
  have hc0 : algebraMap C K c ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at hc
    exact hsP hc
  have hcm := algebraMap_mem_chartRing (K := K) t c⁻¹
  refine ⟨algebraMap C K c⁻¹ * s, mul_mem hcm s.2, ?_, ?_⟩
  · have : algebraMap C K c⁻¹ * (s : K) * h = algebraMap C K c⁻¹ * (a : K) := by
      rw [hxas]
      change _ * (s : K) * ((a : K) * (s : K)⁻¹) = _
      field_simp
    rw [this]
    exact mul_mem hcm a.2
  · have he : algebraMap C K c⁻¹ * (s : K) - 1 =
        algebraMap C K c⁻¹ * (s - algebraMap C K c) := by
      rw [mul_sub, map_inv₀, inv_mul_cancel₀ hc0]
    rw [he, ValuationSubring.mem_nonunits_iff, map_mul]
    exact (mul_le_of_le_one_left zero_le
      ((P.1.valuation_le_one_iff _).mpr (P.algebraMap_mem _))).trans_lt
      (lt_one_of_mem_nonunits hc)

/-- The chart ring of `t` consists of the functions regular where `t` is. -/
theorem mem_chartRing_of_forall {t : K} (ht : Transcendental C t) {a : K}
    (h : ∀ P : Place C K, t ∈ P.1 → a ∈ P.1) : a ∈ chartRing C t := by
  have : Fact (Transcendental C t) := ⟨ht⟩
  have ha := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := chartRing C t) K a fun w ↦ ?_
  · obtain ⟨b, rfl⟩ := ha
    exact b.2
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h1 := (Place.ofChart t w).ord_nonneg_of_mem (h _ (Place.self_mem_ofChart t w))
  rw [Place.ord_ofChart, neg_nonneg] at h1
  have h2 : w.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  rw [← WithZero.exp_log h2, ← WithZero.exp_zero]
  exact WithZero.exp_le_exp.mpr h1

end Places

section Bounds

variable {O : ValuationSubring C} {ϖ : C}

/-- A function integral over the polynomials in `t` is uniformly bounded on the valuations
with `v(t) ≤ 1`. -/
theorem exists_pow_mul_le_one (hO : IsCoatom O) (hϖ : ϖ⁻¹ ∉ O) {t a : K}
    (ha : a ∈ chartRing C t) :
    ∃ N : ℕ, ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      (∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) → v t ≤ 1 →
        v (algebraMap C K ϖ) ^ N * v a ≤ 1 := by
  have hϖO : ϖ ∈ O := (O.mem_or_inv_mem ϖ).resolve_right hϖ
  have hmono {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {π y : Γ} (hπ : π ≤ 1) {m n : ℕ}
      (hmn : m ≤ n) (h : π ^ m * y ≤ 1) : π ^ n * y ≤ 1 :=
    (mul_le_mul_left (pow_le_pow_of_le_one zero_le hπ hmn) y).trans h
  have hpoly : ∀ b ∈ Algebra.adjoin C {t}, ∃ N : ℕ, ∀ {Γ : Type}
      [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      (∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) → v t ≤ 1 →
        v (algebraMap C K ϖ) ^ N * v b ≤ 1 := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨0, fun v _ h ↦ by simpa using h⟩
    | algebraMap c =>
      obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isCoatom hO hϖ c
      refine ⟨n, fun v hv _ ↦ ?_⟩
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
      exact (hv _).mpr hn
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨max m n, fun v hv ht ↦ ?_⟩
      have hπ := (hv ϖ).mpr hϖO
      rw [← map_pow, ← map_mul, mul_add]
      refine (v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow]
      · exact hmono hπ (le_max_left _ _) (hm v hv ht)
      · exact hmono hπ (le_max_right _ _) (hn v hv ht)
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨m + n, fun v hv ht ↦ ?_⟩
      rw [pow_add, map_mul, mul_mul_mul_comm]
      exact mul_le_one' (hm v hv ht) (hn v hv ht)
  obtain ⟨q, hq, hqa⟩ : IsIntegral (Algebra.adjoin C {t}) a := ha
  choose N hN using fun i ↦ hpoly (q.coeff i) (q.coeff i).2
  let M := (Finset.range q.natDegree).sup N
  refine ⟨M, fun v hv ht ↦ ?_⟩
  have hπ := (hv ϖ).mpr hϖO
  by_contra! hlt
  rw [← map_pow, ← map_mul] at hlt
  set y := algebraMap C K ϖ ^ M * a with hy
  have hq0 : q.natDegree ≠ 0 := by
    intro h0
    rw [hq.natDegree_eq_zero.mp h0] at hqa
    simp at hqa
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one,
    one_mul] at hqa
  have hy' : y ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree,
      algebraMap C K ϖ ^ (M * (q.natDegree - i)) * (q.coeff i : K) * y ^ i := by
    have h1 : a ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, (q.coeff i : K) * a ^ i :=
      eq_neg_of_add_eq_zero_right hqa
    rw [hy, mul_pow, h1, mul_neg, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : q.natDegree = (q.natDegree - i) + i := by
      have := Finset.mem_range.mp hi; omega
    rw [mul_pow, ← pow_mul]
    nth_rewrite 1 [hi']
    rw [Nat.mul_add, pow_add]
    ring
  have hle : v (y ^ q.natDegree) ≤ v y ^ (q.natDegree - 1) := by
    rw [hy', Valuation.map_neg]
    refine v.map_sum_le fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [map_mul, map_mul, map_pow, map_pow]
    calc _ ≤ 1 * v y ^ i := by
          refine mul_le_mul_left (hmono hπ (m := N i) ?_ (hN i v hv ht)) _
          exact (Finset.le_sup (Finset.mem_range.mpr hi')).trans
            (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ _ := by
          rw [one_mul]
          exact pow_le_pow_right₀ hlt.le (by omega)
  rw [map_pow] at hle
  exact hle.not_gt (pow_lt_pow_right₀ hlt (by omega))

variable [IsAlgClosed C] [IsFunctionField C K]

/-- **Deep levels are near the zeros.** Prescribe a function `h P` vanishing at each zero `P`
of `t`. If `v(t)` is large, then `v(h P) > 0` for one of the zeros. -/
theorem exists_nonunits_lt_one_of_deep (hO : IsCoatom O) (hϖ : ϖ⁻¹ ∉ O) {t : K}
    (ht : Transcendental C t) (h : Place C K → K)
    (hh : ∀ P : Place C K, 0 < P.ord t → h P ∈ P.1.nonunits) :
    ∃ M : ℕ, ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      (∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) → v t ≤ v (algebraMap C K ϖ) ^ M →
        ∃ P : Place C K, 0 < P.ord t ∧ v (h P) < 1 := by
  classical
  have ht0 := ne_zero_of_transcendental ht
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ (by simp [O.zero_mem])
  have hϖO : ϖ ∈ O := (O.mem_or_inv_mem ϖ).resolve_right hϖ
  let Z := (Place.finite_setOf_ord_pos (k := C) t).toFinset
  have hZ (P : Place C K) : P ∈ Z ↔ 0 < P.ord t := by simp [Z]
  have hreg {P : Place C K} (hP : P ∈ Z) : t ∈ P.1 := P.mem_of_ord_nonneg ((hZ P).mp hP).le
  have hd (P : Z) : ∃ d ∈ chartRing C t, d * h P ∈ chartRing C t ∧ d - 1 ∈ P.1.1.nonunits :=
    exists_denominator ht P.1 (hreg P.2)
      (P.1.1.nonunits_subset (hh P.1 ((hZ P.1).mp P.2)))
  choose d hdS hdh hd1 using hd
  -- two functions vanishing at `P`
  let g (P : Z) (b : Bool) : K := if b then d P - 1 else d P * h P
  have hgS (P b) : g P b ∈ chartRing C t := by
    cases b
    · exact hdh P
    · exact sub_mem (hdS P) (one_mem _)
  have hgP (P : Z) (b) : g P b ∈ P.1.1.nonunits := by
    cases b
    · have h1 : d P ∈ P.1.1 := by
        have := add_mem (P.1.1.nonunits_subset (hd1 P)) P.1.1.one_mem
        simpa using this
      change d P * h P ∈ _
      rw [ValuationSubring.mem_nonunits_iff, map_mul]
      exact (mul_le_of_le_one_left zero_le ((P.1.1.valuation_le_one_iff _).mpr h1)).trans_lt
        (lt_one_of_mem_nonunits (hh P.1 ((hZ P.1).mp P.2)))
    · exact hd1 P
  let e : ℕ := ∑ P ∈ Z, (P.ord t).toNat
  have he (P : Place C K) (hP : P ∈ Z) : P.ord t ≤ e := by
    have := Finset.single_le_sum (f := fun P : Place C K ↦ (P.ord t).toNat)
      (fun _ _ ↦ Nat.zero_le _) hP
    have h2 := Int.self_le_toNat (P.ord t)
    simp only [e]
    omega
  have hquot (f : Z → Bool) : (∏ P, g P (f P)) ^ e / t ∈ chartRing C t := by
    refine mem_chartRing_of_forall ht fun Q hQ ↦ ?_
    have hgQ (P) : g P (f P) ∈ Q.1 := mem_of_mem_chartRing Q.1 Q.algebraMap_mem hQ (hgS P _)
    rcases eq_or_ne (∏ P, g P (f P)) 0 with h0 | h0
    · by_cases he0 : e = 0
      · have hnot : Q ∉ Z := fun hZQ ↦ by
          have := he Q hZQ; have := (hZ Q).mp hZQ; omega
        have hq0 : Q.ord t = 0 := by
          have := Q.ord_nonneg_of_mem hQ; rw [hZ] at hnot; omega
        rw [he0, pow_zero, one_div]
        exact ((Q.ord_eq_zero_iff ht0).mp hq0).2
      · rw [h0, zero_pow he0, zero_div]
        exact Q.1.zero_mem
    refine Q.mem_of_ord_nonneg ?_
    rw [Q.ord_div (pow_ne_zero _ h0) ht0, Q.ord_pow]
    have h1 : 0 ≤ Q.ord (∏ P, g P (f P)) := Q.ord_nonneg_of_mem (prod_mem fun P _ ↦ hgQ P)
    by_cases hQZ : Q ∈ Z
    · have h2 : (∏ P, g P (f P)) ∈ Q.1.nonunits := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨Q, hQZ⟩ : Z)),
          ValuationSubring.mem_nonunits_iff, map_mul]
        exact (mul_le_of_le_one_right zero_le ((Q.1.valuation_le_one_iff _).mpr
          (prod_mem fun P _ ↦ hgQ P))).trans_lt
            (lt_one_of_mem_nonunits (hgP ⟨Q, hQZ⟩ _))
      have h3 := ord_pos_of_mem_nonunits h2 h0
      have h4 := he Q hQZ
      nlinarith
    · have : Q.ord t = 0 := by
        have := Q.ord_nonneg_of_mem hQ; rw [hZ] at hQZ; omega
      rw [this, sub_zero]
      positivity
  choose N hN using fun f : Z → Bool ↦ exists_pow_mul_le_one hO hϖ (hquot f)
  let R := Finset.univ.sup N
  refine ⟨R + Fintype.card Z * e + 1, fun v hv hvt ↦ ?_⟩
  have hπ1 : v (algebraMap C K ϖ) < 1 := by
    by_contra! hge
    apply hϖ
    rw [← hv, map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hge
  have hπ0 : 0 < v (algebraMap C K ϖ) := by simpa [zero_lt_iff] using hϖ0
  set π := v (algebraMap C K ϖ)
  -- some `P` has both functions of value at most `π`
  have hP : ∃ P : Z, ∀ b, v (g P b) < 1 ∧ v (g P b) ≤ π := by
    by_contra! hcon
    have hcon' (P : Z) : ∃ b, π < v (g P b) := by
      obtain ⟨b, hb⟩ := hcon P
      refine ⟨b, ?_⟩
      by_contra! hle
      exact (hb (hle.trans_lt hπ1)).not_ge hle
    choose f hf using hcon'
    have h1 := hN f v hv (hvt.trans (pow_le_one₀ zero_le hπ1.le))
    have h2 : π ^ (Fintype.card Z * e) ≤ v ((∏ P, g P (f P)) ^ e) := by
      rw [map_pow, map_prod, pow_mul]
      refine pow_le_pow_left₀ zero_le ?_ e
      calc π ^ Fintype.card Z = ∏ _P : Z, π := by simp
        _ ≤ _ := Finset.prod_le_prod fun P _ ↦ (hf P).le
    have hvt0 : 0 < v t := v.pos_iff.mpr ht0
    rw [map_div₀, ← mul_div_assoc, div_le_one₀ hvt0] at h1
    have h3 : π ^ (R + Fintype.card Z * e) ≤ π ^ (R + Fintype.card Z * e + 1) := by
      refine le_trans ?_ (h1.trans hvt)
      rw [pow_add]
      exact mul_le_mul' (pow_le_pow_of_le_one zero_le hπ1.le (Finset.le_sup (Finset.mem_univ f)))
        h2
    exact h3.not_gt (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 (Nat.lt_succ_self _))
  obtain ⟨P, hP⟩ := hP
  refine ⟨P.1, (hZ P.1).mp P.2, ?_⟩
  have h1 : v (d P - 1) < 1 := (hP true).1
  have h2 : v (d P * h P) < 1 := (hP false).1
  have h3 : v (d P) = 1 := val_eq_one_of_sub_one v h1
  rwa [map_mul, h3, one_mul] at h2

end Bounds

section Level

/-- The value `τ` has level `x` with respect to `π`: `τ = π ^ x`, by comparison with
rational exponents. -/
def IsLevel {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (π τ : Γ) (x : ℝ) : Prop :=
  ∀ i n : ℕ, 0 < n → ((i : ℝ) / n < x → τ ^ n ≤ π ^ i) ∧ (x < (i : ℝ) / n → π ^ i ≤ τ ^ n)

/-- Between real numbers `0 ≤ a < b` there is a quotient of two natural numbers. -/
theorem exists_nat_div_btwn {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ i n : ℕ, 0 < n ∧ a < (i : ℝ) / n ∧ (i : ℝ) / n < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
  have hq : 0 < q := by exact_mod_cast ha.trans_lt h1
  have he : ((q.num.toNat : ℕ) : ℝ) / q.den = q := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.le)
  exact ⟨q.num.toNat, q.den, q.den_pos, by rwa [he], by rwa [he]⟩

section Group

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {π τ : Γ} {x : ℝ}

/-- At the level `x`, a monomial `π ^ A * τ ^ B` with `0 < A + B * x` has value less than
one. -/
theorem IsLevel.zpow_mul_zpow_lt_one (h : IsLevel π τ x) (hπ0 : 0 < π) (hπ1 : π < 1)
    (hx : 0 < x) {A B : ℤ} (hAB : 0 < A + B * x) : π ^ A * τ ^ B < 1 := by
  obtain ⟨i, n, hn, hpos, hle⟩ : ∃ i n : ℕ, 0 < n ∧ 0 < A * n + B * i ∧
      τ ^ ((n : ℤ) * B) ≤ π ^ ((i : ℤ) * B) := by
    rcases lt_trichotomy B 0 with hB | rfl | hB
    · have hB' : (B : ℝ) < 0 := by exact_mod_cast hB
      have h1 : x < (A : ℝ) / (-B) := by rw [lt_div_iff₀ (by linarith)]; linarith
      obtain ⟨i, n, hn, hi, hi'⟩ := exists_nat_div_btwn hx.le h1
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨i, n, hn, ?_, ?_⟩
      · rw [div_lt_div_iff₀ hn' (by linarith)] at hi'
        have : (0 : ℝ) < A * n + B * i := by linarith
        exact_mod_cast this
      · have h2 := (h i n hn).2 hi
        obtain ⟨b, rfl⟩ : ∃ b : ℕ, B = -b := ⟨B.natAbs, by omega⟩
        rw [mul_neg, mul_neg, zpow_neg, zpow_neg, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (pow_pos hπ0 _) _) (pow_le_pow_left₀ zero_le h2 b)
    · exact ⟨0, 1, one_pos, by simpa using hAB, by simp⟩
    · have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have h1 : max (-(A : ℝ) / B) 0 < x :=
        max_lt (by rw [div_lt_iff₀ hB']; linarith) hx
      obtain ⟨i, n, hn, hi, hi'⟩ := exists_nat_div_btwn (le_max_right _ _) h1
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨i, n, hn, ?_, ?_⟩
      · have h3 := (le_max_left _ _).trans_lt hi
        rw [div_lt_div_iff₀ hB' hn'] at h3
        have : (0 : ℝ) < A * n + B * i := by linarith
        exact_mod_cast this
      · have h2 := (h i n hn).1 hi'
        obtain ⟨b, rfl⟩ : ∃ b : ℕ, B = b := ⟨B.natAbs, by omega⟩
        rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ zero_le h2 b
  by_contra! hge
  refine (one_le_pow₀ hge (n := n)).not_gt ?_
  calc (π ^ A * τ ^ B) ^ n = π ^ (A * n) * τ ^ ((n : ℤ) * B) := by
        rw [mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm B]
    _ ≤ π ^ (A * n) * π ^ ((i : ℤ) * B) := mul_le_mul_right hle _
    _ = π ^ (A * n + B * i) := by rw [← zpow_add₀ hπ0.ne', mul_comm (i : ℤ)]
    _ < 1 := by
        rw [← zpow_zero π]
        exact zpow_lt_zpow_right_of_lt_one₀ hπ0 hπ1 hpos

end Group

/-- At irrational `x`, integers with `A + B x = 0` vanish. -/
theorem eq_zero_of_irrational {x : ℝ} (hx : Irrational x) {A B : ℤ}
    (h : (A : ℝ) + B * x = 0) : A = 0 ∧ B = 0 := by
  have hB : B = 0 := by
    by_contra hB
    exact ((hx.intCast_mul hB).intCast_add A).ne_zero h
  subst hB
  exact ⟨by simpa using h, rfl⟩

/-- The value of a nonzero constant is a rational power of that of `ϖ`. -/
def HasTorsionValues (O : ValuationSubring C) (ϖ : C) : Prop :=
  ∀ c : C, c ≠ 0 → ∃ m : ℕ, 0 < m ∧ ∃ i : ℤ, O.valuation c ^ m = O.valuation ϖ ^ i

/-- The valuation `v` extends that of the constants, and the function `u` has level `x`. -/
structure AtLevel (O : ValuationSubring C) (ϖ : C) (u : K) (x : ℝ) {Γ : Type}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) : Prop where
  consts : ∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O
  level : IsLevel (v (algebraMap C K ϖ)) (v u) x

variable {O : ValuationSubring C} {ϖ : C}

section Point

variable {u : K} {x : ℝ} {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

/-- A constant that is a unit of `O` has value one. -/
theorem consts_eq_one (hv : ∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) {c : C}
    (h : O.valuation c = 1) : v (algebraMap C K c) = 1 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h
  refine le_antisymm ((hv c).mpr ((O.valuation_le_one_iff c).mp h.le)) ?_
  have h1 : v (algebraMap C K c⁻¹) ≤ 1 :=
    (hv _).mpr ((O.valuation_le_one_iff _).mp (by rw [map_inv₀, h, inv_one]))
  rw [map_inv₀, map_inv₀] at h1
  exact (inv_le_one₀ (v.pos_iff.mpr ((map_ne_zero _).mpr hc))).mp h1

/-- A relation between the values in `O` of a constant and of `ϖ` also holds for `v`. -/
theorem consts_pow_eq (hv : ∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) (hϖ : ϖ ≠ 0) {c : C}
    {m : ℕ} {i : ℤ} (h : O.valuation c ^ m = O.valuation ϖ ^ i) :
    v (algebraMap C K c) ^ m = v (algebraMap C K ϖ) ^ i := by
  have h0 : O.valuation ϖ ^ i ≠ 0 := zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hϖ)
  have h1 := consts_eq_one (v := v) hv (c := c ^ m / ϖ ^ i)
    (by rw [map_div₀, map_pow, map_zpow₀, h, div_self h0])
  rw [map_div₀, map_pow, map_zpow₀, map_div₀, map_pow, map_zpow₀] at h1
  exact (div_eq_one_iff_eq (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr
    ((map_ne_zero _).mpr hϖ)))).mp h1

/-- The value of `ϖ` lies strictly between zero and one. -/
theorem consts_pos_lt_one (hv : ∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) (hϖ : ϖ⁻¹ ∉ O) :
    0 < v (algebraMap C K ϖ) ∧ v (algebraMap C K ϖ) < 1 := by
  have h0 : ϖ ≠ 0 := by rintro rfl; exact hϖ (by simp [O.zero_mem])
  refine ⟨v.pos_iff.mpr ((map_ne_zero _).mpr h0), ?_⟩
  by_contra! hge
  apply hϖ
  rw [← hv, map_inv₀, map_inv₀]
  exact inv_le_one_of_one_le₀ hge

/-- Comparison of two monomials at a level. -/
theorem AtLevel.monomial_lt (h : AtLevel O ϖ u x v) (hϖ : ϖ⁻¹ ∉ O) (hu : u ≠ 0) (hx : 0 < x)
    {c c' : C} (hc : c ≠ 0) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {i i' : ℤ}
    (hi : O.valuation c ^ m = O.valuation ϖ ^ i) (hi' : O.valuation c' ^ m' = O.valuation ϖ ^ i')
    {J J' : ℤ} (hlt : (i : ℝ) / m + J * x < i' / m' + J' * x) :
    v (algebraMap C K c') * v u ^ J' < v (algebraMap C K c) * v u ^ J := by
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ (by simp [O.zero_mem])
  obtain ⟨hπ0, hπ1⟩ := consts_pos_lt_one h.consts hϖ
  have h1 := consts_pow_eq h.consts hϖ0 hi
  have h2 := consts_pow_eq h.consts hϖ0 hi'
  have hτ : 0 < v u := v.pos_iff.mpr hu
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have hc0 : 0 < v (algebraMap C K c) := v.pos_iff.mpr ((map_ne_zero _).mpr hc)
  have hpos : 0 < v (algebraMap C K c) * v u ^ J := mul_pos hc0 (zpow_pos hτ _)
  have hAB : (0 : ℝ) < ((i' * m - i * m' : ℤ) : ℝ) + (((J' - J) * (m * m') : ℤ) : ℝ) * x := by
    have h3 : 0 < (i' / m' + J' * x - ((i : ℝ) / m + J * x)) * (m * m') :=
      mul_pos (sub_pos.mpr hlt) (mul_pos hmr hmr')
    have h4 : (i' / m' + J' * x - ((i : ℝ) / m + J * x)) * (m * m') =
        i' * m - i * m' + (J' - J) * (m * m') * x := by
      field_simp
      ring
    rw [h4] at h3
    push_cast
    exact h3
  have h5 := h.level.zpow_mul_zpow_lt_one hπ0 hπ1 hx hAB
  rw [← div_lt_one₀ hpos]
  by_contra! hge
  refine (one_le_pow₀ hge (n := m * m')).not_gt (lt_of_eq_of_lt ?_ h5)
  rw [mul_div_mul_comm, mul_pow, div_pow, ← zpow_sub₀ hτ.ne', mul_comm m m', pow_mul, h2,
    mul_comm m' m, pow_mul, h1, ← zpow_natCast (_ ^ i'), ← zpow_natCast (_ ^ i), ← zpow_mul,
    ← zpow_mul, ← zpow_sub₀ hπ0.ne', ← zpow_natCast (_ ^ (J' - J)), ← zpow_mul]
  push_cast
  rfl

/-- Whether a monomial is integral depends only on the level. -/
theorem AtLevel.monomial_le_one_iff (h : AtLevel O ϖ u x v) (hϖ : ϖ⁻¹ ∉ O) (hu : u ≠ 0)
    (hx : 0 < x) (hxi : Irrational x) {c : C} (hc : c ≠ 0) {m : ℕ} (hm : 0 < m) {i : ℤ}
    (hi : O.valuation c ^ m = O.valuation ϖ ^ i) {J : ℤ} :
    v (algebraMap C K c) * v u ^ J ≤ 1 ↔ 0 ≤ (i : ℝ) / m + J * x := by
  have h1 : O.valuation (1 : C) ^ 1 = O.valuation ϖ ^ (0 : ℤ) := by simp
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · intro hle
    by_contra! hlt
    have := h.monomial_lt hϖ hu hx hc hm one_pos hi h1 (J := J) (J' := 0)
      (by simpa using hlt)
    simp only [map_one, zpow_zero, mul_one] at this
    exact this.not_ge hle
  · intro hle
    rcases hle.lt_or_eq with hlt | heq
    · have := h.monomial_lt hϖ hu hx one_ne_zero one_pos hm h1 hi (J := 0) (J' := J)
        (by simpa using hlt)
      simp only [map_one, zpow_zero, mul_one] at this
      exact this.le
    · obtain ⟨h2, h3⟩ := eq_zero_of_irrational hxi (A := i) (B := J * m) (by
        push_cast
        have : ((i : ℝ) / m + J * x) * m = i + J * m * x := by field_simp
        rw [← this, ← heq, zero_mul])
      have hJ : J = 0 := (mul_eq_zero.mp h3).resolve_right (by exact_mod_cast hm.ne')
      subst h2 hJ
      have h4 : O.valuation c = 1 :=
        (pow_eq_one_iff_of_nonneg zero_le hm.ne').mp (by simpa using hi)
      rw [zpow_zero, mul_one, consts_eq_one h.consts h4]

end Point

/-- Among monomials with different exponents one dominates at all points of an irrational
level. -/
theorem exists_dominant (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O) {u : K} (hu : u ≠ 0)
    {x : ℝ} (hx : 0 < x) (hxi : Irrational x) {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (c : ι → C) (hc : ∀ j ∈ S, c j ≠ 0) (J : ι → ℤ) (hJ : Set.InjOn J S) :
    ∃ j₀ ∈ S, ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      AtLevel O ϖ u x v → ∀ j ∈ S, j ≠ j₀ →
        v (algebraMap C K (c j)) * v u ^ J j < v (algebraMap C K (c j₀)) * v u ^ J j₀ := by
  have hT' (j : ι) : ∃ (m : ℕ) (i : ℤ), 0 < m ∧
      (j ∈ S → O.valuation (c j) ^ m = O.valuation ϖ ^ i) := by
    by_cases hj : j ∈ S
    · obtain ⟨m, hm, i, hi⟩ := hT (c j) (hc j hj)
      exact ⟨m, i, hm, fun _ ↦ hi⟩
    · exact ⟨1, 0, one_pos, fun h ↦ (hj h).elim⟩
  choose m i hm hi using hT'
  obtain ⟨j₀, hj₀, hmin⟩ := S.exists_min_image (fun j ↦ (i j : ℝ) / m j + J j * x) hS
  refine ⟨j₀, hj₀, fun v hv j hj hne ↦ hv.monomial_lt hϖ hu hx (hc _ hj₀)
    (hm _) (hm _) (hi _ hj₀) (hi _ hj) (lt_of_le_of_ne (hmin j hj) fun heq ↦ hne ?_)⟩
  have h1 : (0 : ℝ) < m j := by exact_mod_cast hm j
  have h2 : (0 : ℝ) < m j₀ := by exact_mod_cast hm j₀
  obtain ⟨-, h3⟩ := eq_zero_of_irrational hxi (A := i j₀ * m j - i j * m j₀)
    (B := (J j₀ - J j) * (m j * m j₀)) (by
      push_cast
      have h4 : ((i j₀ : ℝ) / m j₀ + J j₀ * x - (i j / m j + J j * x)) * (m j * m j₀) = 0 := by
        rw [heq]; ring
      rw [← h4]
      field_simp
      ring)
  have h5 : J j₀ - J j = 0 := (mul_eq_zero.mp h3).resolve_right (by
    exact_mod_cast (Nat.mul_pos (hm j) (hm j₀)).ne')
  exact hJ hj hj₀ (by omega)

/-- On an irrational level of `u` each nonzero element of `C(u)` has the value of a monomial. -/
theorem exists_monomial_of_mem_adjoin (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O) {u : K}
    (hu : Transcendental C u) {x : ℝ} (hx : 0 < x) (hxi : Irrational x) {a : K}
    (ha : a ∈ C⟮u⟯) (ha0 : a ≠ 0) :
    ∃ (c : C) (J : ℤ), c ≠ 0 ∧ ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation K Γ), AtLevel O ϖ u x v → v a = v (algebraMap C K c) * v u ^ J := by
  have hu0 := ne_zero_of_transcendental hu
  have hpoly (f : C[X]) (hf : f ≠ 0) :
      ∃ (c : C) (J : ℤ), c ≠ 0 ∧ ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
        (v : Valuation K Γ), AtLevel O ϖ u x v →
          v (Polynomial.aeval u f) = v (algebraMap C K c) * v u ^ J := by
    obtain ⟨j, hj, hdom⟩ := exists_dominant hT hϖ hu0 hx hxi f.support
      (Polynomial.nonempty_support_iff.mpr hf) f.coeff (fun j hj ↦ Polynomial.mem_support_iff.mp hj)
      (fun j ↦ (j : ℤ)) (fun _ _ _ _ h ↦ Nat.cast_injective h)
    refine ⟨f.coeff j, j, Polynomial.mem_support_iff.mp hj, fun v hv ↦ ?_⟩
    rw [Polynomial.aeval_eq_sum_range' (n := f.natDegree + 1) (Nat.lt_succ_self _),
      ← Finset.sum_subset (s₁ := f.support) (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))
        (fun i _ hi ↦ by rw [Polynomial.notMem_support_iff.mp hi, zero_smul])]
    rw [v.map_sum_eq_of_lt hj]
    · rw [Algebra.smul_def, map_mul, map_pow, zpow_natCast]
    · intro i hi
      obtain ⟨hi, hne⟩ := Finset.mem_sdiff.mp hi
      have := hdom v hv i hi (by simpa using hne)
      simpa only [Algebra.smul_def, map_mul, map_pow, zpow_natCast] using this
  obtain ⟨f, g, rfl⟩ := IntermediateField.mem_adjoin_simple_iff C _ |>.mp ha
  obtain ⟨hf0, hg0⟩ := div_ne_zero_iff.mp ha0
  obtain ⟨c, J, hc, h1⟩ := hpoly f (by rintro rfl; simp at hf0)
  obtain ⟨c', J', hc', h2⟩ := hpoly g (by rintro rfl; simp at hg0)
  refine ⟨c / c', J - J', div_ne_zero hc hc', fun v hv ↦ ?_⟩
  rw [map_div₀, h1 v hv, h2 v hv, map_div₀, map_div₀,
    zpow_sub₀ ((Valuation.ne_zero_iff v).mpr hu0), mul_div_mul_comm]

/-- If a function `s` satisfies `v(s ^ n) = v(u)` on an irrational level of `u`, where `n` is
the degree of `u`, then the level is a single point. -/
theorem level_unique_of_root [IsFunctionField C K] (hT : HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    {u : K} (hu : Transcendental C u) {x : ℝ} (hx : 0 < x) (hxi : Irrational x) {s : K} {n : ℕ}
    (hn : Module.finrank C⟮u⟯ K = n)
    (hs : ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      AtLevel O ϖ u x v → v s ^ n = v u)
    {Γ Γ' : Type} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
    {v : Valuation K Γ} {v' : Valuation K Γ'} (hv : AtLevel O ϖ u x v)
    (hv' : AtLevel O ϖ u x v') (a : K) : v a ≤ 1 ↔ v' a ≤ 1 := by
  classical
  have := finiteDimensional_adjoin hu
  have hn0 : 0 < n := hn ▸ Module.finrank_pos
  have hu0 := ne_zero_of_transcendental hu
  -- the value of a nonzero combination of the powers of `s`
  have key (f : Fin n → C⟮u⟯) (hf : f ≠ 0) : ∃ (c : C) (J : ℤ), c ≠ 0 ∧
      ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ), AtLevel O ϖ u x v →
        v (∑ j, f j • s ^ (j : ℕ)) ^ n = v (algebraMap C K c) * v u ^ J := by
    let S := Finset.univ.filter fun j ↦ f j ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hf
      exact ⟨j, by simpa [S] using hj⟩
    have hmon (j : Fin n) : ∃ (c : C) (J : ℤ), j ∈ S → c ≠ 0 ∧
        ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
          AtLevel O ϖ u x v → v (f j : K) = v (algebraMap C K c) * v u ^ J := by
      by_cases hj : j ∈ S
      · obtain ⟨c, J, h⟩ := exists_monomial_of_mem_adjoin hT hϖ hu hx hxi (f j).2
          (by simpa [S] using hj)
        exact ⟨c, J, fun _ ↦ h⟩
      · exact ⟨0, 0, fun h ↦ (hj h).elim⟩
    choose c J hcJ using hmon
    obtain ⟨j₀, hj₀, hdom⟩ := exists_dominant hT hϖ hu0 hx hxi S hS (fun j ↦ c j ^ n)
      (fun j hj ↦ pow_ne_zero _ (hcJ j hj).1) (fun j ↦ n * J j + (j : ℕ)) (by
        intro j _ j' _ h
        have h : (n : ℤ) * J j + (j : ℕ) = n * J j' + (j' : ℕ) := h
        have h1 := congrArg (· % (n : ℤ)) h
        simp only [Int.mul_add_emod_self_left] at h1
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2),
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j'.2)] at h1
        exact Fin.ext (by exact_mod_cast h1))
    have hval {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
        (hv : AtLevel O ϖ u x v) (j) (hj : j ∈ S) : v (f j • s ^ (j : ℕ)) ^ n =
          v (algebraMap C K (c j ^ n)) * v u ^ ((n : ℤ) * J j + (j : ℕ)) := by
      have hτ : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu0
      rw [Algebra.smul_def, map_mul, show algebraMap C⟮u⟯ K (f j) = (f j : K) from rfl,
        (hcJ j hj).2 v hv, mul_pow, mul_pow, map_pow, map_pow, map_pow, ← pow_mul,
        mul_comm (j : ℕ), pow_mul (v s), hs v hv, zpow_add₀ hτ, zpow_natCast, mul_assoc,
        mul_comm (n : ℤ), zpow_mul, zpow_natCast]
    refine ⟨c j₀ ^ n, n * J j₀ + (j₀ : ℕ), pow_ne_zero _ (hcJ j₀ hj₀).1, fun v hv ↦ ?_⟩
    rw [← hval v hv j₀ hj₀, ← Finset.sum_subset (Finset.filter_subset (fun j ↦ f j ≠ 0) _)
      (fun j _ hj ↦ by
        have : f j = 0 := by simpa using hj
        rw [this, zero_smul]), v.map_sum_eq_of_lt hj₀]
    intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_sdiff.mp hj
    refine lt_of_pow_lt_pow_left₀ n zero_le ?_
    rw [hval v hv j hj, hval v hv j₀ hj₀]
    exact hdom v hv j hj (by simpa using hne)
  have hli : LinearIndependent C⟮u⟯ fun j : Fin n ↦ s ^ (j : ℕ) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf0 j
    by_contra hj
    obtain ⟨c, J, hc, h⟩ := key f (fun h ↦ hj (congrFun h j))
    have h1 := h v hv
    rw [hf0, map_zero, zero_pow hn0.ne'] at h1
    exact mul_ne_zero ((Valuation.ne_zero_iff v).mpr ((map_ne_zero _).mpr hc))
      (zpow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hu0)) h1.symm
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hn])
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hsum : ∑ j, b.repr a j • s ^ (j : ℕ) = a := by
    conv_rhs => rw [← b.sum_repr a]
    simp [b]
  obtain ⟨c, J, hc, h⟩ := key (fun j ↦ b.repr a j) (fun h ↦ ha (by
    rw [← hsum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [congrFun h j]; simp))
  rw [hsum] at h
  obtain ⟨m, hm, i, hi⟩ := hT c hc
  rw [← pow_le_one_iff_of_nonneg zero_le hn0.ne', h v hv,
    ← pow_le_one_iff_of_nonneg (a := v' a) zero_le hn0.ne', h v' hv',
    hv.monomial_le_one_iff hϖ hu0 hx hxi hc hm hi, hv'.monomial_le_one_iff hϖ hu0 hx hxi hc hm hi]

end Level

section Main

variable {O : ValuationSubring C} {ϖ : C} [IsAlgClosed C] [IsFunctionField C K]

/-- At a level above the natural number `M`, the value is at most `π ^ M`. -/
theorem isLevel_le {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {π τ : Γ} {x : ℝ}
    (h : IsLevel π τ x) {M : ℕ} (hM : (M : ℝ) < x) : τ ≤ π ^ M := by
  simpa using (h M 1 one_pos).1 (by simpa using hM)

/-- A quotient of powers with orders cancelling at `P` becomes congruent to one after
rescaling the denominator. -/
theorem exists_rescale (P : Place C K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) {n e : ℕ}
    (he : 0 < e) (h : n * P.ord f = e * P.ord g) :
    ∃ c : C, c ≠ 0 ∧ f ^ n / (algebraMap C K c * g) ^ e - 1 ∈ P.1.nonunits := by
  have h0 : f ^ n / g ^ e ≠ 0 := div_ne_zero (pow_ne_zero _ hf) (pow_ne_zero _ hg)
  have h1 : P.ord (f ^ n / g ^ e) = 0 := by
    rw [P.ord_div (pow_ne_zero _ hf) (pow_ne_zero _ hg), P.ord_pow, P.ord_pow, h, sub_self]
  obtain ⟨hm, hm'⟩ := (P.ord_eq_zero_iff h0).mp h1
  obtain ⟨c, hc⟩ := exists_sub_mem_nonunits P hm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero] at hc
    have := ord_pos_of_mem_nonunits hc h0
    omega
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c he
  have hd0 : d ≠ 0 := by rintro rfl; exact hc0 (by rw [← hd, zero_pow he.ne'])
  refine ⟨d, hd0, ?_⟩
  have hc0' : algebraMap C K c ≠ 0 := (map_ne_zero _).mpr hc0
  have heq : f ^ n / (algebraMap C K d * g) ^ e - 1 =
      algebraMap C K c⁻¹ * (f ^ n / g ^ e - algebraMap C K c) := by
    rw [mul_pow, ← map_pow, hd, mul_sub, map_inv₀, inv_mul_cancel₀ hc0']
    field_simp
  rw [heq, ValuationSubring.mem_nonunits_iff, map_mul]
  exact (mul_le_of_le_one_left zero_le
    ((P.1.valuation_le_one_iff _).mpr (P.algebraMap_mem _))).trans_lt (lt_one_of_mem_nonunits hc)

/-- If `f ^ n / g ^ e` is congruent to one, then `v f ^ n = v g ^ e`. -/
theorem pow_eq_pow_of_div_sub_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {f g : K} (hg : g ≠ 0) {n e : ℕ} (h : v (f ^ n / g ^ e - 1) < 1) :
    v f ^ n = v g ^ e := by
  have h1 := val_eq_one_of_sub_one v h
  rw [map_div₀, map_pow, map_pow] at h1
  exact (div_eq_one_iff_eq (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hg))).mp h1

/-- **A deep irrational level around one point is a single point.** Let `P` be the only zero
of `u`. On a sufficiently deep irrational level of `u` there is only one valuation. -/
theorem exists_depth_level_unique (hO : IsCoatom O) (hϖ : ϖ⁻¹ ∉ O) (hT : HasTorsionValues O ϖ)
    {u : K} (hu : Transcendental C u) (P : Place C K) (hP : 0 < P.ord u)
    (huniq : ∀ Q : Place C K, 0 < Q.ord u → Q = P) :
    ∃ M : ℕ, ∀ x : ℝ, M < x → Irrational x → ∀ {Γ Γ' : Type}
      [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
      (v : Valuation K Γ) (v' : Valuation K Γ'), AtLevel O ϖ u x v → AtLevel O ϖ u x v' →
        ∀ a, v a ≤ 1 ↔ v' a ≤ 1 := by
  have hu0 := ne_zero_of_transcendental hu
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.ord u = n := ⟨_, (Int.toNat_of_nonneg hP.le).symm⟩
  have hdeg : Module.finrank C⟮u⟯ K = n := by
    have h := Place.sum_ord_mul_deg_zeros (k := C) u hu
    have hs : (Place.finite_setOf_ord_pos (k := C) u).toFinset = {P} := by
      ext Q
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      exact ⟨huniq Q, fun h ↦ h ▸ hP⟩
    rw [hs, Finset.sum_singleton, deg_eq_one, hn] at h
    push_cast at h
    omega
  obtain ⟨s, hs⟩ := P.exists_ord_eq_one
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨c, hc, hh⟩ := exists_rescale P hu0 hs0 (n := 1) (e := n) (by omega)
    (by rw [hs, hn]; ring)
  have hs1 : algebraMap C K c * s ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hc) hs0
  obtain ⟨M, hM⟩ := exists_nonunits_lt_one_of_deep hO hϖ hu
    (fun _ ↦ u ^ 1 / (algebraMap C K c * s) ^ n - 1) (fun Q hQ ↦ by rw [huniq Q hQ]; exact hh)
  refine ⟨M, fun x hx hxi _ _ _ _ v v' hv hv' a ↦ ?_⟩
  refine level_unique_of_root hT hϖ hu ((Nat.cast_nonneg M).trans_lt hx) hxi hdeg
    (s := algebraMap C K c * s) (fun w hw ↦ ?_) hv hv' a
  obtain ⟨-, -, h⟩ := hM w hw.consts (isLevel_le hw.level hx)
  rw [← pow_eq_pow_of_div_sub_one hs1 h, pow_one]

/-- **Deep levels translate into levels around single points.** There are finitely many
functions `u i`, each with a single zero, such that at every valuation deep enough for `t`
the values of `t` and of some `u i` are related by the orders of the two functions at that
zero, and every deep irrational level of `u i` is a single point. -/
theorem exists_local_functions (hO : IsCoatom O) (hϖ : ϖ⁻¹ ∉ O) (hT : HasTorsionValues O ϖ)
    {t : K} (ht : Transcendental C t) :
    ∃ (ι : Type) (_ : Finite ι) (u : ι → K) (n e : ι → ℕ) (M : ℕ),
      (∀ i, Transcendental C (u i) ∧ 0 < n i ∧ 0 < e i) ∧
      (∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
        (∀ c : C, v (algebraMap C K c) ≤ 1 ↔ c ∈ O) → v t ≤ v (algebraMap C K ϖ) ^ M →
          ∃ i, v t ^ n i = v (u i) ^ e i) ∧
      ∀ i, ∀ x : ℝ, M < x → Irrational x → ∀ {Γ Γ' : Type}
        [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
        (v : Valuation K Γ) (v' : Valuation K Γ'), AtLevel O ϖ (u i) x v →
          AtLevel O ϖ (u i) x v' → ∀ a, v a ≤ 1 ↔ v' a ≤ 1 := by
  classical
  have ht0 := ne_zero_of_transcendental ht
  have hloc (P : Place C K) : ∃ (u : K) (n e : ℕ), Transcendental C u ∧ 0 < n ∧
      (0 < P.ord t → 0 < e) ∧ 0 < P.ord u ∧ (∀ Q : Place C K, 0 < Q.ord u → Q = P) ∧
      (0 < P.ord t → t ^ n / u ^ e - 1 ∈ P.1.nonunits) := by
    obtain ⟨u, hu, hPu, huniq⟩ := exists_ord_pos_unique P
    have hu0 := ne_zero_of_transcendental hu
    by_cases hP : 0 < P.ord t
    · obtain ⟨c, hc, h⟩ := exists_rescale P ht0 hu0 (n := (P.ord u).toNat)
        (e := (P.ord t).toNat) (by omega)
        (by rw [Int.toNat_of_nonneg hPu.le, Int.toNat_of_nonneg hP.le, mul_comm])
      have hord (Q : Place C K) : Q.ord (algebraMap C K c * u) = Q.ord u := by
        rw [Q.ord_mul ((map_ne_zero _).mpr hc) hu0, Q.ord_algebraMap_base, zero_add]
      refine ⟨algebraMap C K c * u, _, _, ?_, by omega, fun _ ↦ by omega, by rwa [hord],
        fun Q hQ ↦ huniq Q (by rwa [hord] at hQ), fun _ ↦ h⟩
      intro halg
      apply hu
      have := (isAlgebraic_algebraMap (R := C) (A := K) c⁻¹).mul halg
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
    · exact ⟨u, 1, 0, hu, one_pos, fun h ↦ (hP h).elim, hPu, huniq, fun h ↦ (hP h).elim⟩
  choose u n e hu hn he hPu huniq hh using hloc
  obtain ⟨M, hM⟩ := exists_nonunits_lt_one_of_deep hO hϖ ht
    (fun P ↦ t ^ n P / u P ^ e P - 1) hh
  choose M' hM' using fun P ↦ exists_depth_level_unique hO hϖ hT (hu P) P (hPu P) (huniq P)
  let Z := {P : Place C K | 0 < P.ord t}
  have hZ : Finite Z := Place.finite_setOf_ord_pos t
  have : Fintype Z := Fintype.ofFinite Z
  let R := max M (Finset.univ.sup fun P : Z ↦ M' P)
  have hϖO : ϖ ∈ O := (O.mem_or_inv_mem ϖ).resolve_right hϖ
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin Z
  refine ⟨Fin m, inferInstance, fun i ↦ u (f.symm i), fun i ↦ n (f.symm i),
    fun i ↦ e (f.symm i), R, fun i ↦ ⟨hu _, hn _, he _ (f.symm i).2⟩, fun v hv h ↦ ?_,
    fun i x hx ↦ hM' _ x (lt_of_le_of_lt ?_ hx)⟩
  · obtain ⟨P, hP, h1⟩ := hM v hv (h.trans
      (pow_le_pow_of_le_one zero_le ((hv ϖ).mpr hϖO) (le_max_left _ _)))
    refine ⟨f ⟨P, hP⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact pow_eq_pow_of_div_sub_one (ne_zero_of_transcendental (hu P)) h1
  · exact_mod_cast (Finset.le_sup (f := fun P : Z ↦ M' P) (Finset.mem_univ (f.symm i))).trans
      (le_max_right _ _)

end Main

end SectionConjecture.Phase2.DeepLevels
