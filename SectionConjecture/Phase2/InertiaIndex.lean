import SectionConjecture.Phase2.HorizontalInertia

/-!
# Horizontal indices from powers of inertia

The converse of `inertia_pow_fixes_of_index`. If the `n`-th powers of all horizontal inertia
elements fix a finite extension `D` of the geometric function field `K₀`, then `n` kills the
quotient of value groups at each horizontal valuation. An inertia element can move an `e`-th
root of a uniformizer of `K₀` by any `e`-th root of unity, where `e` is the ramification
index of `D` over `K₀`.

With the forward direction this gives the pullback step of `lem:horizontal-closure` in §3 of
*The p-adic section conjecture*: a bound on the ramification of `k̄(t)(y)` over the line
`k̄(t)` bounds the ramification of `K₀(y)` over `K₀`.
-/

namespace SectionConjecture.Phase2

open Polynomial _root_.ValuationSubring
open scoped Pointwise

section Order

variable {A : Type*} [Field A] {o : A → ℤ}

private theorem order_one (homul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) :
    o 1 = 0 := by
  have h := homul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private theorem order_pow (homul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {a : A} (ha : a ≠ 0) (m : ℕ) : o (a ^ m) = m * o a := by
  induction m with
  | zero => simp [order_one homul]
  | succ m ih =>
    rw [pow_succ, homul _ _ (pow_ne_zero m ha) ha, ih]
    push_cast
    ring

private theorem order_zpow (homul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {a : A} (ha : a ≠ 0) (m : ℤ) : o (a ^ m) = m * o a := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast, order_pow homul ha]
  · have h := homul (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), order_one homul, order_pow homul ha] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end Order

section Radical

variable {E M Γ₀ : Type*} [Field E] [Field M] [Algebra E M]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀) {o : E → ℤ}

/-- Let `ρ` be an `e`-th root of a uniformizer `π₀` of a discretely valued base `E`.
A polynomial of degree less than `e` takes the same value at all such roots, and it vanishes
at none of them unless it is zero: its terms have distinct values. -/
private theorem valuation_aeval_root
    (hole : ∀ a b : E, a ≠ 0 → b ≠ 0 →
      (v (algebraMap E M a) ≤ v (algebraMap E M b) ↔ o b ≤ o a))
    (homul : ∀ a b : E, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {π₀ : E} (hπ₀0 : π₀ ≠ 0) (hπ₀ : o π₀ = 1) {e : ℕ} (he : 0 < e)
    {ρ ρ' : M} (hρ : ρ ^ e = algebraMap E M π₀) (hρ' : ρ' ^ e = algebraMap E M π₀)
    (q : E[X]) (hq : q.natDegree < e) :
    v (aeval ρ q) = v (aeval ρ' q) ∧ (q ≠ 0 → aeval ρ q ≠ 0) := by
  classical
  have hπM : algebraMap E M π₀ ≠ 0 := (_root_.map_ne_zero _).mpr hπ₀0
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    rw [zero_pow he.ne'] at hρ
    exact hπM hρ.symm
  have hvρ0 : v ρ ≠ 0 := (_root_.map_ne_zero v).mpr hρ0
  have hvρ : v ρ' = v ρ :=
    (pow_left_inj₀ zero_le zero_le he.ne').mp (by rw [← map_pow, ← map_pow, hρ, hρ'])
  let f : ℕ → Γ₀ := fun i ↦ v (algebraMap E M (q.coeff i)) * v ρ ^ i
  have hterm (r : M) (hr : v r = v ρ) (i : ℕ) : v (q.coeff i • r ^ i) = f i := by
    rw [Algebra.smul_def, map_mul, map_pow, hr]
  have hdist (i j : ℕ) (hij : i < j) (hje : j < e) (hi : q.coeff i ≠ 0)
      (hj : q.coeff j ≠ 0) : f i ≠ f j := by
    intro h
    have h1 : v (algebraMap E M (q.coeff i)) =
        v (algebraMap E M (q.coeff j)) * v ρ ^ (j - i) := by
      apply mul_right_cancel₀ (pow_ne_zero i hvρ0)
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
      exact h
    have h2 : v (algebraMap E M (q.coeff i ^ e)) =
        v (algebraMap E M (q.coeff j ^ e * π₀ ^ (j - i))) := by
      simp only [map_mul, map_pow]
      rw [h1, mul_pow, ← pow_mul, mul_comm (j - i) e, pow_mul, ← map_pow v ρ e, hρ]
    have hae : q.coeff i ^ e ≠ 0 := pow_ne_zero e hi
    have hbe : q.coeff j ^ e * π₀ ^ (j - i) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e hj) (pow_ne_zero _ hπ₀0)
    have h3 := (hole _ _ hae hbe).mp h2.le
    have h4 := (hole _ _ hbe hae).mp h2.ge
    rw [homul _ _ (pow_ne_zero e hj) (pow_ne_zero _ hπ₀0), order_pow homul hj,
      order_pow homul hπ₀0, hπ₀, order_pow homul hi] at h3 h4
    have hd0 : (0 : ℤ) < ((j - i : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hij
    have hde : ((j - i : ℕ) : ℤ) < e := by exact_mod_cast (Nat.sub_le j i).trans_lt hje
    have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg e
    rcases le_or_gt (o (q.coeff i) - o (q.coeff j)) 0 with hc | hc
    · have h5 := mul_nonpos_of_nonneg_of_nonpos he0 hc
      rw [mul_sub] at h5
      linarith
    · have h5 := mul_le_mul_of_nonneg_left
        (show (1 : ℤ) ≤ o (q.coeff i) - o (q.coeff j) by omega) he0
      rw [mul_sub, mul_one] at h5
      linarith
  by_cases hq0 : q = 0
  · subst hq0
    simp
  obtain ⟨j, hj, hjmax⟩ := q.support.exists_max_image f (support_nonempty.mpr hq0)
  have hjc : q.coeff j ≠ 0 := mem_support_iff.mp hj
  have hje : j < e := (le_natDegree_of_mem_supp j hj).trans_lt hq
  have hfj : f j ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero v).mpr ((_root_.map_ne_zero _).mpr hjc))
      (pow_ne_zero j hvρ0)
  have hlt (i : ℕ) (hi : i ∈ Finset.range e \ {j}) : f i < f j := by
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
    by_cases hci : q.coeff i = 0
    · simp only [f, hci, map_zero, zero_mul]
      exact zero_lt_iff.mpr hfj
    · refine lt_of_le_of_ne (hjmax i (mem_support_iff.mpr hci)) fun h ↦ ?_
      rcases lt_or_gt_of_ne hi.2 with h' | h'
      · exact hdist i j h' hje hci hjc h
      · exact hdist j i h' hi.1 hjc hci h.symm
  have hval (r : M) (hr : v r = v ρ) : v (aeval r q) = f j := by
    rw [aeval_eq_sum_range' hq, v.map_sum_eq_of_lt (Finset.mem_range.mpr hje) fun i hi ↦ by
      rw [hterm r hr, hterm r hr]
      exact hlt i hi]
    exact hterm r hr j
  refine ⟨by rw [hval ρ rfl, hval ρ' hvρ], fun _ h ↦ hfj ?_⟩
  rw [← hval ρ rfl, h, map_zero]

/-- An `e`-th root of a uniformizer has minimal polynomial `X ^ e - π₀`. -/
private theorem minpoly_eq_X_pow_sub_C
    (hole : ∀ a b : E, a ≠ 0 → b ≠ 0 →
      (v (algebraMap E M a) ≤ v (algebraMap E M b) ↔ o b ≤ o a))
    (homul : ∀ a b : E, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {π₀ : E} (hπ₀0 : π₀ ≠ 0) (hπ₀ : o π₀ = 1) {e : ℕ} (he : 0 < e)
    {ρ : M} (hρ : ρ ^ e = algebraMap E M π₀) : minpoly E ρ = X ^ e - C π₀ := by
  refine (minpoly.unique E ρ (monic_X_pow_sub_C π₀ he.ne') (by simp [hρ])
    fun q hqm hq ↦ ?_).symm
  rw [degree_X_pow_sub_C he]
  by_contra hlt
  have hnd : q.natDegree < e := by
    rwa [not_le, degree_eq_natDegree hqm.ne_zero, Nat.cast_lt] at hlt
  exact (valuation_aeval_root v hole homul hπ₀0 hπ₀ he hρ hρ q hnd).2 hqm.ne_zero hq

omit [LinearOrderedCommGroupWithZero Γ₀] in
/-- Elements of `E(ρ)` are values at `ρ` of polynomials of degree less than `e`. -/
private theorem exists_aeval_eq_of_mem_adjoin {π₀ : E} {e : ℕ} (he : 0 < e) {ρ : M}
    (hρ : ρ ^ e = algebraMap E M π₀) {x : M} (hx : x ∈ IntermediateField.adjoin E {ρ}) :
    ∃ q : E[X], q.natDegree < e ∧ aeval ρ q = x := by
  have hroot : aeval ρ (X ^ e - C π₀) = 0 := by simp [hρ]
  have hint : IsIntegral E ρ :=
    ⟨_, monic_X_pow_sub_C π₀ he.ne', by rwa [aeval_def] at hroot⟩
  have hx' : x ∈ (IntermediateField.adjoin E {ρ}).toSubalgebra := hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).mp hx'
  refine ⟨q %ₘ (X ^ e - C π₀), ?_, aeval_modByMonic_eq_self_of_root hroot⟩
  have hne : (X ^ e - C π₀ : E[X]) ≠ 1 := fun h ↦ by
    have := congrArg natDegree h
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    omega
  simpa only [natDegree_X_pow_sub_C] using
    natDegree_modByMonic_lt q (monic_X_pow_sub_C π₀ he.ne') hne

/-- Automorphisms over `E` preserve values on `E(ρ)`, for an `e`-th root `ρ` of a
uniformizer. -/
private theorem valuation_apply_of_mem_adjoin
    (hole : ∀ a b : E, a ≠ 0 → b ≠ 0 →
      (v (algebraMap E M a) ≤ v (algebraMap E M b) ↔ o b ≤ o a))
    (homul : ∀ a b : E, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {π₀ : E} (hπ₀0 : π₀ ≠ 0) (hπ₀ : o π₀ = 1) {e : ℕ} (he : 0 < e)
    {ρ : M} (hρ : ρ ^ e = algebraMap E M π₀) (τ : M ≃ₐ[E] M) {x : M}
    (hx : x ∈ IntermediateField.adjoin E {ρ}) : v (τ x) = v x := by
  obtain ⟨q, hq, rfl⟩ := exists_aeval_eq_of_mem_adjoin he hρ hx
  have hτρ : τ ρ ^ e = algebraMap E M π₀ := by rw [← map_pow, hρ, AlgEquiv.commutes]
  rw [← aeval_algHom_apply]
  exact (valuation_aeval_root v hole homul hπ₀0 hπ₀ he hτρ hρ q hq).1

end Radical

section Converse

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- Nonzero algebraic constants have value one at a horizontal valuation. -/
private theorem valuation_coe_eq_one {P : Place k F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver k F W P) {c : Kbar k F} (hc : c ≠ 0) : W.valuation (c : Ω F) = 1 := by
  have hc' : (c : Ω F) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  have hpos : 0 < W.valuation (c : Ω F) := zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hc')
  have h1 := (W.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hW c)
  have h2 := (W.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hW c⁻¹)
  rw [IntermediateField.coe_inv, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

variable [CharZero k]

/-- The normalized order at a horizontal valuation on the geometric function field. -/
theorem exists_order_geometricBase (hF : IsCurveFunctionField k F) {P : Place k F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P) :
    ∃ o : K₀ → ℤ,
      (∀ a b : K₀, a ≠ 0 → b ≠ 0 →
        (W.valuation (a : Ω F) ≤ W.valuation (b : Ω F) ↔ o b ≤ o a)) ∧
      (∀ a b : K₀, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) ∧
      ∃ π : K₀, π ≠ 0 ∧ o π = 1 := by
  have : FiniteDimensional K₀ (⊥ : IntermediateField K₀ (Ω F)) :=
    Module.finite_of_finrank_eq_succ IntermediateField.finrank_bot
  obtain ⟨o, hole, homul, π, hπ0, hπ⟩ :=
    exists_order_of_finite hF hW (⊥ : IntermediateField K₀ (Ω F))
  let ε := IntermediateField.botEquiv K₀ (Ω F)
  have hε (a : K₀) : ((ε.symm a : (⊥ : IntermediateField K₀ (Ω F))) : Ω F) = a := by
    rw [IntermediateField.botEquiv_symm]
    rfl
  refine ⟨fun a ↦ o (ε.symm a), fun a b ha hb ↦ ?_, fun a b ha hb ↦ ?_, ε π, ?_, ?_⟩
  · have h := hole (ε.symm a) (ε.symm b) (by simpa using ha) (by simpa using hb)
    rwa [hε, hε] at h
  · simp only [map_mul]
    exact homul _ _ (by simpa using ha) (by simpa using hb)
  · simpa using hπ0
  · simpa using hπ

/-- Inertia acts trivially on residues at a horizontal valuation. -/
private theorem valuation_apply_sub_lt_one (hF : IsCurveFunctionField k F) {P : Place k F}
    {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P) {τ : Gal(Ω F / F)}
    (hres : res k F τ = 1) (hst : τ • W = W) {z : Ω F} (hz : z ∈ W) :
    W.valuation (τ z - z) < 1 := by
  have hmem (y : Ω F) : τ y ∈ W ↔ y ∈ W := by
    have h := smul_mem_pointwise_smul_iff (g := τ) (S := W) (x := y)
    rw [hst] at h
    exact h
  have hlt (y : Ω F) (hy : W.valuation y < 1) : W.valuation (τ y) < 1 := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hpos : 0 < W.valuation (τ y) :=
      zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero τ).mpr hy0))
    have hypos : 0 < W.valuation y := zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hy0)
    by_contra h
    have h1 : (τ y)⁻¹ ∈ W := by
      rw [← W.valuation_le_one_iff, map_inv₀]
      exact (inv_le_one₀ hpos).mpr (not_lt.mp h)
    rw [← map_inv₀, hmem, ← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ hypos] at h1
    exact not_lt.mpr h1 hy
  obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hW ⟨z, hz⟩
  have hzc : W.valuation (z - c) < 1 := by
    refine (W.valuation_lt_one_iff (⟨z, hz⟩ - ⟨c, hc⟩)).mp ?_
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  have hτc : τ (c : Ω F) = c := by
    rw [← res_apply_coe k F, hres]
    rfl
  have he : τ z - z = τ (z - c) - (z - c) := by
    rw [map_sub, hτc]
    ring
  rw [he]
  exact (W.valuation.map_sub _ _).trans_lt (max_lt (hlt _ hzc) hzc)

/-- Powers of an element of value less than one are cofinal at a horizontal valuation. -/
private theorem exists_valuation_pow_lt_of_lt_one (hF : IsCurveFunctionField k F)
    {P : Place k F} {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P) {x : Ω F}
    (hx : W.valuation x < 1) (hx0 : x ≠ 0) {b : Ω F} (hb : b ≠ 0) :
    ∃ m : ℕ, W.valuation x ^ m < W.valuation b := by
  let E := IntermediateField.adjoin K₀ {x, b}
  have hint : ∀ z ∈ ({x, b} : Set (Ω F)), IsIntegral K₀ z :=
    fun z _ ↦ (Algebra.IsIntegral.isIntegral (R := F) z).tower_top
  have : FiniteDimensional K₀ E := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨o, hole, homul, -, -, -⟩ := exists_order_of_finite hF hW E
  let xE : E := ⟨x, IntermediateField.subset_adjoin K₀ _ (Set.mem_insert x {b})⟩
  let bE : E := ⟨b, IntermediateField.subset_adjoin K₀ _ (Set.mem_insert_of_mem x rfl)⟩
  have hxE0 : xE ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hbE0 : bE ≠ 0 := fun h ↦ hb (congrArg Subtype.val h)
  have hxpos : 0 < o xE := by
    have h := hole 1 xE one_ne_zero hxE0
    rw [show ((1 : E) : Ω F) = 1 from rfl, map_one, order_one homul] at h
    by_contra hneg
    exact not_lt.mpr (h.mpr (not_lt.mp hneg)) hx
  refine ⟨(o bE).toNat + 1, ?_⟩
  have hcoe : ((xE ^ ((o bE).toNat + 1) : E) : Ω F) = x ^ ((o bE).toNat + 1) :=
    SubmonoidClass.coe_pow xE _
  rw [← map_pow, ← hcoe, ← not_le]
  intro h
  have h' := (hole bE _ hbE0 (pow_ne_zero _ hxE0)).mp h
  rw [order_pow homul hxE0, Nat.cast_add, Nat.cast_one] at h'
  have h1 : o bE ≤ ((o bE).toNat : ℤ) := Int.self_le_toNat (o bE)
  have h2 : (0 : ℤ) ≤ ((o bE).toNat : ℤ) := Nat.cast_nonneg _
  nlinarith

/-- **From inertia powers to horizontal indices**, the converse of
`inertia_pow_fixes_of_index`. If the `n`-th powers of all horizontal inertia elements fix `D`,
then `n` kills the quotient of value groups at each horizontal valuation. An inertia element
moves an `e`-th root of a uniformizer of `K₀` by a primitive `e`-th root of unity, where `e`
is the ramification index of `D` over `K₀`. This is the tame ramification behind
`lem:horizontal-closure` in §3 of *The p-adic section conjecture*. -/
theorem horizontal_index_of_inertia_pow_fixes (hF : IsCurveFunctionField k F)
    {D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D] {n : ℕ}
    (hfix : ∀ σ ∈ inertiaSet k F, ∀ x ∈ D, (σ ^ n) x = x) :
    ∀ (P : Place k F) (W : ValuationSubring (Ω F)), LiesOver k F W P →
      ∀ x ∈ D, ∃ a : K₀, W.valuation x ^ n = W.valuation (a : Ω F) := by
  intro P W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨o, hole, homul, π, hπ0, hπ⟩ := exists_order_of_finite hF hW D
  obtain ⟨o₀, hole₀, homul₀, π₀, hπ₀0, hπ₀⟩ := exists_order_geometricBase hF hW
  obtain ⟨π₀D, hπ₀Dc, hπ₀Dalg⟩ :
      ∃ d : D, (d : Ω F) = (π₀ : Ω F) ∧ algebraMap K₀ D π₀ = d := ⟨_, rfl, rfl⟩
  have hπ₀D0 : π₀D ≠ 0 := by
    rw [← hπ₀Dalg]
    exact (_root_.map_ne_zero _).mpr hπ₀0
  have hπ₀M : (π₀ : Ω F) ≠ 0 := fun h ↦ hπ₀0 (Subtype.ext h)
  -- `π₀` has value less than one, so its order `e` in `D` is positive.
  have hv₀ : W.valuation (π₀ : Ω F) < 1 := by
    have h := hole₀ 1 π₀ one_ne_zero hπ₀0
    rw [order_one homul₀, hπ₀, show ((1 : K₀) : Ω F) = 1 from rfl, map_one] at h
    by_contra h'
    have := h.mp (not_lt.mp h')
    omega
  have hoπ₀ : 0 < o π₀D := by
    have h := hole 1 π₀D one_ne_zero hπ₀D0
    rw [order_one homul, show ((1 : D) : Ω F) = 1 from rfl, map_one, hπ₀Dc] at h
    by_contra hneg
    exact not_lt.mpr (h.mpr (not_lt.mp hneg)) hv₀
  obtain ⟨e, he_eq⟩ : ∃ e : ℕ, (e : ℤ) = o π₀D :=
    ⟨(o π₀D).toNat, Int.toNat_of_nonneg hoπ₀.le⟩
  have he : 0 < e := by omega
  have hdvd : e ∣ n := by
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (π₀ : Ω F) he
    have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
    have : CharZero (Kbar k F) :=
      charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
    have : NeZero (e : Kbar k F) := ⟨Nat.cast_ne_zero.mpr he.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kbar k F) e
    have hζK : (ζ : Ω F) ∈ K₀ := IntermediateField.subset_adjoin F _ ζ.property
    have hζe : (ζ : Ω F) ^ e = 1 := by
      simpa using congrArg (fun z : Kbar k F ↦ (z : Ω F)) hζ.pow_eq_one
    have hζρ : ((ζ : Ω F) * ρ) ^ e = algebraMap K₀ (Ω F) π₀ := by
      rw [mul_pow, hζe, one_mul, hρ]
      rfl
    have hmin (r : Ω F) (hr : r ^ e = algebraMap K₀ (Ω F) π₀) :
        minpoly K₀ r = X ^ e - C π₀ :=
      minpoly_eq_X_pow_sub_C W.valuation (fun a b ha hb ↦ hole₀ a b ha hb) homul₀ hπ₀0
        hπ₀ he hr
    -- An automorphism over `K₀` moving `ρ` to `ζ ρ`.
    have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
    have : IsAlgClosure K₀ (Ω F) := ⟨inferInstance, inferInstance⟩
    obtain ⟨τ, hτ⟩ : (ζ : Ω F) * ρ ∈ MulAction.orbit ((Ω F) ≃ₐ[K₀] (Ω F)) ρ :=
      (Normal.minpoly_eq_iff_mem_orbit (F := K₀) (Ω F)).mp (by rw [hmin _ hζρ, hmin _ hρ])
    have hτρ : τ ρ = (ζ : Ω F) * ρ := hτ
    let σ₀ : Gal(Ω F / F) := τ.restrictScalars F
    -- Adjust it to stabilize `W`, keeping it on `K₀(ρ)`.
    let C : Subfield (Ω F) := (IntermediateField.adjoin K₀ {ρ}).toSubfield
    have hKC (a : Ω F) (ha : a ∈ K₀) : a ∈ C :=
      (IntermediateField.adjoin K₀ {ρ}).algebraMap_mem ⟨a, ha⟩
    have hFC : (algebraMap F (Ω F)).fieldRange ≤ C := by
      rintro _ ⟨f, rfl⟩
      exact hKC _ ((K₀).algebraMap_mem f)
    have hρC : ρ ∈ C := IntermediateField.mem_adjoin_simple_self K₀ ρ
    have hagree : ∀ x ∈ C, x ∈ σ₀ • W ↔ x ∈ W := by
      intro x hx
      rw [mem_pointwise_smul_iff_inv_smul_mem, ← W.valuation_le_one_iff,
        ← W.valuation_le_one_iff]
      have h := valuation_apply_of_mem_adjoin W.valuation (fun a b ha hb ↦ hole₀ a b ha hb)
        homul₀ hπ₀0 hπ₀ he hρ τ⁻¹ hx
      have hinv : σ₀⁻¹ • x = (τ⁻¹ : (Ω F) ≃ₐ[K₀] (Ω F)) x := rfl
      rw [hinv, h]
    obtain ⟨g, hgC, hg⟩ := exists_smul_eq_of_agree_on_subfield C hFC (σ₀ • W) W hagree
    let σ : Gal(Ω F / F) := g * σ₀
    have hσK (a : Ω F) (ha : a ∈ K₀) : σ a = a := by
      change g (τ a) = a
      rw [show τ a = a from τ.commutes ⟨a, ha⟩]
      exact hgC a (hKC a ha)
    have hσρ : σ ρ = (ζ : Ω F) * ρ := by
      change g (τ ρ) = _
      rw [hτρ]
      exact hgC _ (C.mul_mem (hKC _ hζK) hρC)
    have hstσ : σ • W = W := by rw [mul_smul, hg]
    have hres : res k F σ = 1 := by
      refine AlgEquiv.ext fun c ↦ Subtype.ext ?_
      rw [res_apply_coe, AlgEquiv.one_apply]
      exact hσK c (IntermediateField.subset_adjoin F _ c.property)
    have hfixπ : (σ ^ n) (π : Ω F) = π :=
      hfix σ (mem_inertiaSet_of_geometric_stabilizer hF hW σ hres hstσ) π π.property
    -- Compare `π` with `ρ`: their quotient is a unit moved by `ζ ^ n`.
    have hσζ : σ (ζ : Ω F) = ζ := hσK _ hζK
    have hσpow (j : ℕ) : (σ ^ j) ρ = (ζ : Ω F) ^ j * ρ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσζ, hσρ]
        ring
    have hρ0 : ρ ≠ 0 := by
      rintro rfl
      rw [zero_pow he.ne'] at hρ
      exact hπ₀M hρ.symm
    have hvπρ : W.valuation (π : Ω F) = W.valuation ρ := by
      apply (pow_left_inj₀ zero_le zero_le he.ne').mp
      have h1 : o (π ^ e) = o π₀D := by
        rw [order_pow homul hπ0, hπ, ← he_eq, mul_one]
      have h2 : W.valuation ((π ^ e : D) : Ω F) = W.valuation (π₀D : Ω F) :=
        le_antisymm ((hole _ _ (pow_ne_zero e hπ0) hπ₀D0).mpr h1.ge)
          ((hole _ _ hπ₀D0 (pow_ne_zero e hπ0)).mpr h1.le)
      rw [SubmonoidClass.coe_pow, hπ₀Dc] at h2
      rw [← map_pow, ← map_pow, hρ, h2]
    have hw : W.valuation ((π : Ω F) / ρ) = 1 := by
      rw [map_div₀, hvπρ, div_self ((_root_.map_ne_zero _).mpr hρ0)]
    have hresn : res k F (σ ^ n) = 1 := by rw [map_pow, hres, one_pow]
    have hstn : (σ ^ n) • W = W :=
      MulAction.mem_stabilizer_iff.mp (pow_mem (MulAction.mem_stabilizer_iff.mpr hstσ) n)
    have hlt := valuation_apply_sub_lt_one hF hW hresn hstn
      ((W.valuation_le_one_iff _).mp hw.le)
    have hζ0 : (ζ : Ω F) ≠ 0 := fun h ↦ hζ.ne_zero he.ne' (Subtype.ext h)
    have heq : (σ ^ n) ((π : Ω F) / ρ) - (π : Ω F) / ρ =
        (π : Ω F) / ρ * (((ζ ^ n)⁻¹ - 1 : Kbar k F) : Ω F) := by
      rw [map_div₀, hfixπ, hσpow]
      push_cast
      field_simp
    rw [heq, map_mul, hw, one_mul] at hlt
    by_contra hndvd
    have hne : (ζ ^ n)⁻¹ - 1 ≠ 0 := by
      intro h
      apply hndvd
      apply hζ.dvd_of_pow_eq_one
      rw [sub_eq_zero, inv_eq_one] at h
      exact h
    exact not_lt.mpr (valuation_coe_eq_one hW hne).ge hlt
  intro x hx
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨1, by simp⟩
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0, zero_pow hn]⟩
  obtain ⟨m, rfl⟩ := hdvd
  let xD : D := ⟨x, hx⟩
  have hxD0 : xD ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  refine ⟨π₀ ^ ((m : ℤ) * o xD), ?_⟩
  have haD0 : π₀D ^ ((m : ℤ) * o xD) ≠ 0 := zpow_ne_zero _ hπ₀D0
  have hord : o (xD ^ (e * m)) = o (π₀D ^ ((m : ℤ) * o xD)) := by
    rw [order_pow homul hxD0, order_zpow homul hπ₀D0, ← he_eq]
    push_cast
    ring
  have hv : W.valuation ((xD ^ (e * m) : D) : Ω F) =
      W.valuation ((π₀D ^ ((m : ℤ) * o xD) : D) : Ω F) :=
    le_antisymm ((hole _ _ (pow_ne_zero _ hxD0) haD0).mpr hord.ge)
      ((hole _ _ haD0 (pow_ne_zero _ hxD0)).mpr hord.le)
  have hc2 : ((π₀D ^ ((m : ℤ) * o xD) : D) : Ω F) =
      ((π₀ ^ ((m : ℤ) * o xD) : K₀) : Ω F) := by
    rw [← hπ₀Dalg, ← map_zpow₀]
    rfl
  rw [hc2, SubmonoidClass.coe_pow, map_pow] at hv
  exact hv

/-- **Inertia powers from the line.** Let `t` be a nonconstant element of `K₀`. If `n` kills
the value-group index of `k̄(t)(y)` over `k̄(t)` at every horizontal valuation, then the `n`-th
power of every horizontal inertia element fixes `y`. -/
theorem inertia_pow_apply_eq_of_line_index (hF : IsCurveFunctionField k F)
    {t : K₀} (ht : (t : Ω F) ∉ Kbar k F) (y : Ω F) (n : ℕ)
    (hram : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
        ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
          V.valuation x ^ n = V.valuation (a : Ω F)) :
    ∀ σ ∈ inertiaSet k F, (σ ^ n) y = y := by
  rintro _ ⟨W, P, hW, τ, hτ, rfl⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : CharZero (Ω F) :=
    charZero_of_injective_algebraMap (algebraMap F (Ω F)).injective
  have hres := res_eq_one_of_mem_inertiaSubgroup hW τ hτ
  have hst : (τ : Gal(Ω F / F)) • W = W := MulAction.mem_stabilizer_iff.mp τ.property
  let T := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
  let L := IntermediateField.adjoin T {y}
  have hTK (a : Ω F) (ha : a ∈ T) : a ∈ K₀ := by
    have hle : T.toSubfield ≤ (K₀).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        exact IntermediateField.subset_adjoin F _ c.property
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact t.property
    exact hle ha
  have hcL (c : Kbar k F) : (c : Ω F) ∈ L := L.algebraMap_mem ⟨c, T.algebraMap_mem c⟩
  have htL : (t : Ω F) ∈ L :=
    L.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩
  -- The order on `K₀(y)` restricts to `L = k̄(t)(y)`.
  let E := IntermediateField.adjoin K₀ {y}
  have hyint : IsIntegral K₀ y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  have : FiniteDimensional K₀ E := IntermediateField.adjoin.finiteDimensional hyint
  have hLE (z : Ω F) (hz : z ∈ L) : z ∈ E := by
    have hle : L.toSubfield ≤ E.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨a, rfl⟩
        exact E.algebraMap_mem ⟨a, hTK a a.property⟩
      · intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        exact IntermediateField.mem_adjoin_simple_self K₀ y
    exact hle hz
  obtain ⟨o, hole, homul, -, -, -⟩ := exists_order_of_finite hF hW E
  have hlt (a : E) (ha : a ≠ 0) : W.valuation (a : Ω F) < 1 ↔ 0 < o a := by
    have h := hole 1 a one_ne_zero ha
    rw [show ((1 : E) : Ω F) = 1 from rfl, map_one, order_one homul] at h
    rw [← not_le, h, not_le]
  -- An element of `L` of value less than one, from `t`.
  have hex : ∃ u ∈ L, u ≠ 0 ∧ W.valuation u < 1 := by
    have ht0 : (t : Ω F) ≠ 0 := fun h ↦ ht (h ▸ zero_mem _)
    rcases le_or_gt (W.valuation (t : Ω F)) 1 with h | h
    · have htW := (W.valuation_le_one_iff _).mp h
      obtain ⟨c, hc, hct⟩ := exists_residue_eq_of_liesOver_curve hF hW ⟨t, htW⟩
      refine ⟨t - c, L.sub_mem htL (hcL c), fun h0 ↦ ht ?_, ?_⟩
      · rw [sub_eq_zero.mp h0]
        exact c.property
      · refine (W.valuation_lt_one_iff (⟨t, htW⟩ - ⟨c, hc⟩)).mp ?_
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
        exact hct
    · refine ⟨(t : Ω F)⁻¹, L.inv_mem htL, inv_ne_zero ht0, ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  -- A uniformizer of `L`: an element of least positive order.
  classical
  have hexo : ∃ m : ℕ, ∃ u : E, (u : Ω F) ∈ L ∧ u ≠ 0 ∧ 0 < o u ∧ o u = m := by
    obtain ⟨u, huL, hu0, hu1⟩ := hex
    let uE : E := ⟨u, hLE u huL⟩
    have huE0 : uE ≠ 0 := fun h ↦ hu0 (congrArg Subtype.val h)
    have hpos := (hlt uE huE0).mp hu1
    exact ⟨(o uE).toNat, uE, huL, huE0, hpos, (Int.toNat_of_nonneg hpos.le).symm⟩
  obtain ⟨x, hxL, hx0, hxpos, hxm⟩ := Nat.find_spec hexo
  have hmin (u : E) (hu : (u : Ω F) ∈ L) (hu0 : u ≠ 0) (hpos : 0 < o u) : o x ≤ o u := by
    have := Nat.find_min' hexo ⟨u, hu, hu0, hpos, (Int.toNat_of_nonneg hpos.le).symm⟩
    omega
  have hx0' : (x : Ω F) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hx1 : W.valuation (x : Ω F) < 1 := (hlt x hx0).mpr hxpos
  have hunif : ∀ u ∈ L.toSubfield, W.valuation u < 1 →
      W.valuation u ≤ W.valuation (x : Ω F) := by
    intro u hu hu1
    by_cases h0 : u = 0
    · rw [h0, map_zero]
      exact zero_le
    · let uE : E := ⟨u, hLE u hu⟩
      have huE0 : uE ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
      exact (hole uE x huE0 hx0).mpr (hmin uE hu huE0 ((hlt uE huE0).mp hu1))
  have hresid : ∀ z, W.valuation z ≤ 1 →
      ∃ c ∈ (Kbar k F).toSubfield, W.valuation (z - c) < 1 := by
    intro z hz
    have hzW : z ∈ W := (W.valuation_le_one_iff z).mp hz
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hW ⟨z, hzW⟩
    refine ⟨c, c.property, (W.valuation_lt_one_iff (⟨z, hzW⟩ - ⟨c, hc⟩)).mp ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  have hσ (z : Ω F) : W.valuation ((τ : Gal(Ω F / F)) z) ≤ 1 ↔ W.valuation z ≤ 1 := by
    rw [W.valuation_le_one_iff, W.valuation_le_one_iff]
    have h := smul_mem_pointwise_smul_iff (g := (τ : Gal(Ω F / F))) (S := W) (x := z)
    rw [hst] at h
    exact h
  obtain ⟨a, ha⟩ := hram P W hW x hxL
  exact pow_apply_eq_of_valuation_pow_eq (C := (Kbar k F).toSubfield) (D := L.toSubfield)
    (fun c hc ↦ hcL ⟨c, hc⟩)
    (fun c hc ↦ (W.valuation_le_one_iff c).mpr (coe_mem_of_liesOver hW ⟨c, hc⟩))
    hresid hσ
    (fun c hc ↦ apply_eq_of_mem_geometricBase hres (IntermediateField.subset_adjoin F _ hc))
    hxL hx0' hx1 hunif (fun b hb ↦ exists_valuation_pow_lt_of_lt_one hF hW hx1 hx0' hb) hn
    (L.algebraMap_mem a) (apply_eq_of_mem_geometricBase hres (hTK a a.property)) ha
    y (IntermediateField.mem_adjoin_simple_self T y)

end Converse

end SectionConjecture.Phase2
