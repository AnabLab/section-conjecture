import SectionConjecture.Phase2.BranchDisks
import SectionConjecture.Phase2.Patching.Collar
import SectionConjecture.Phase2.PointedSplitting
import SectionConjecture.Standard.InertiaRamification

/-!
# A cover of the punctured line near a geometric point

In §3, `lem:local-normal-form`, of *The p-adic section conjecture* (6 October 2026), a cover is
described near a geometric zero of the parameter `t`, which is given by a horizontal valuation `V`.
Here we check the hypotheses of `PointedSplitting.lean`. The valuation `V` is a geometric point of
the affine curve where `t` is finite, and `t` is a uniformizer there. The ramification index
determines the values on the cover. The functions on the cover that are regular over the punctured
line are a finite module over those on the line.
-/

namespace SectionConjecture.Phase2

open Standard Polynomial
open scoped TensorProduct
open WeilCurves.FunctionField (chartRing)

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))
local notation "B₀" => (⊥ : IntermediateField K₀ (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants

omit [CharZero k] in
/-- Nonzero constants are units at a horizontal valuation. -/
private theorem valuation_constant {P : Place k F} {V : ValuationSubring (Ω F)}
    (hV : LiesOver k F V P) {c : Kbar k F} (hc : c ≠ 0) : V.valuation (c : Ω F) = 1 := by
  have hc' : (c : Ω F) ≠ 0 := fun h ↦ hc (Subtype.ext h)
  have h := (V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV c⁻¹)
  rw [IntermediateField.coe_inv, map_inv₀, inv_le_one₀ (V.valuation.pos_iff.mpr hc')] at h
  exact le_antisymm ((V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV c)) h

/-- Modulo the maximal ideal, every integral element is a constant. -/
private theorem exists_constant_sub_lt (hF : IsCurveFunctionField k F) {P : Place k F}
    {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) {x : Ω F} (hx : V.valuation x ≤ 1) :
    ∃ c : Kbar k F, V.valuation (x - c) < 1 := by
  let y : V := ⟨x, (V.valuation_le_one_iff _).mp hx⟩
  obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver_curve hF hV y
  refine ⟨c, (V.valuation_lt_one_iff (y - ⟨c, hc⟩)).mp ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact h

/-- A horizontal valuation where `T` is integral is a geometric point of the affine curve on which
`T` is finite, as in §3, `lem:local-normal-form`, of *The p-adic section conjecture* (6 October
2026). -/
theorem isGeometricPoint_chartRing (hF : IsCurveFunctionField k F) {P : Place k F}
    {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) {T : K₀}
    (hT : V.valuation (T : Ω F) ≤ 1) :
    IsGeometricPoint (chartRing (Kbar k F) T) V.valuation where
  le_one a := (V.valuation_le_one_iff _).mpr
    (WeilCurves.FunctionField.mem_of_mem_chartRing (V.comap (algebraMap K₀ (Ω F)))
      (fun c ↦ coe_mem_of_liesOver hV c) ((V.valuation_le_one_iff _).mp hT) a.2)
  exists_sub_lt x hx := by
    obtain ⟨c, hc⟩ := exists_constant_sub_lt hF hV hx
    exact ⟨⟨algebraMap (Kbar k F) K₀ c,
      WeilCurves.FunctionField.algebraMap_mem_chartRing T c⟩, hc⟩
  natCast n hn := by
    have : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
    exact valuation_constant hV (c := n) (Nat.cast_ne_zero.mpr hn)
  exists_pow_lt _ _ hx hy := exists_pow_lt_valuation_of_isCoatom (isCoatom_of_liesOver hF hV) hx hy

/-- The values of a field with a normalized order are the powers of the value of a uniformizer. -/
private theorem valuation_eq_zpow_of_order {D M Γ₀ : Type*} [Field D] [Field M] [Algebra D M]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀) {o : D → ℤ}
    (hole : ∀ a b : D, a ≠ 0 → b ≠ 0 →
      (v (algebraMap D M a) ≤ v (algebraMap D M b) ↔ o b ≤ o a))
    (homul : ∀ a b : D, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {π : D} (hπ : π ≠ 0) (hoπ : o π = 1) {x : D} (hx : x ≠ 0) :
    v (algebraMap D M x) = v (algebraMap D M π) ^ o x := by
  let f : Dˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun a ↦ .ofAdd (o a)) fun a b ↦
      congrArg Multiplicative.ofAdd (homul a b a.ne_zero b.ne_zero)
  have hf : o (π ^ o x) = o x := by
    have h := congrArg Multiplicative.toAdd (map_zpow f (Units.mk0 π hπ) (o x))
    simpa [f, hoπ] using h
  have h0 : π ^ o x ≠ 0 := zpow_ne_zero _ hπ
  rw [← map_zpow₀, ← map_zpow₀]
  exact le_antisymm ((hole _ _ hx h0).mpr hf.le) ((hole _ _ h0 hx).mpr hf.ge)

/-- A normalized order is positive exactly on the maximal ideal. -/
private theorem valuation_lt_one_iff_of_order {D M Γ₀ : Type*} [Field D] [Field M] [Algebra D M]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation M Γ₀) {o : D → ℤ}
    (hole : ∀ a b : D, a ≠ 0 → b ≠ 0 →
      (v (algebraMap D M a) ≤ v (algebraMap D M b) ↔ o b ≤ o a))
    (homul : ∀ a b : D, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) {x : D} (hx : x ≠ 0) :
    v (algebraMap D M x) < 1 ↔ 0 < o x := by
  have h1 : o 1 = 0 := by
    have h := homul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    omega
  rw [← not_le, ← h1, ← not_le, ← hole 1 x one_ne_zero hx, map_one, map_one]

/-- A function of order one at a place stays a uniformizer after extending the constants. See §3,
`lem:local-normal-form`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_valuation_eq_zpow (hF : IsCurveFunctionField k F) {P : Place k F} {t : F}
    (ht : P.ord t = 1) {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) {a : K₀}
    (ha : a ≠ 0) : ∃ n : ℤ, V.valuation (a : Ω F) = V.valuation (algebraMap F (Ω F) t) ^ n := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at ht
    exact zero_ne_one ht
  obtain ⟨o, hole, homul, π, hπ, hoπ⟩ := exists_order_geometricBase hF hV
  have hzpow {x : K₀} (hx : x ≠ 0) := valuation_eq_zpow_of_order V.valuation hole homul hπ hoπ hx
  have hlt {x : K₀} (hx : x ≠ 0) := valuation_lt_one_iff_of_order V.valuation hole homul hx
  have hle (x : F) (hx : x ≠ 0) :
      V.valuation (algebraMap F (Ω F) x) ≤ 1 ↔ 0 ≤ P.ord x := by
    rw [V.valuation_le_one_iff, hV, or_iff_right hx]
  have hpos (x : F) (hx : x ≠ 0) : 0 < V.valuation (algebraMap F (Ω F) x) :=
    V.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr hx)
  -- `t` has the value of `π`: compare with a function on the original curve.
  let T := algebraMap F K₀ t
  have hT0 : T ≠ 0 := (_root_.map_ne_zero _).mpr ht0
  have hoT : o T = 1 := by
    have h1 := (hlt hT0).mp (valuation_lt_one_of_mem_maxSubmodule hV
      (.inr (by rw [ht]; exact Int.zero_lt_one)))
    obtain ⟨f, hf⟩ := exists_valuation_eq_of_mem_geometricBase hF hV π.2
    have hf0 : f ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, Valuation.zero_iff] at hf
      exact hπ (Subtype.ext hf)
    have hford : 1 ≤ P.ord f := by
      by_contra! hn
      have h := (hle f⁻¹ (inv_ne_zero hf0)).mpr (by rw [P.ord_inv hf0]; omega)
      rw [map_inv₀, map_inv₀, inv_le_one₀ (hpos f hf0), ← hf] at h
      exact h.not_gt ((hlt hπ).mpr (by omega))
    have h := (hle (f * t⁻¹) (mul_ne_zero hf0 (inv_ne_zero ht0))).mpr
      (by rw [P.ord_mul hf0 (inv_ne_zero ht0), P.ord_inv ht0, ht]; omega)
    rw [map_mul, map_inv₀, map_mul, map_inv₀, ← hf, ← div_eq_mul_inv,
      div_le_one₀ (hpos t ht0)] at h
    have := (hole π T hπ hT0).mp h
    omega
  have h := hzpow hT0
  rw [hoT, zpow_one] at h
  exact ⟨o a, (hzpow ha).trans (congrArg (· ^ o a) h.symm)⟩

/-- If `e` is the index of the value groups of a finite cover at `V`, then the value of an `e`-th
root of the parameter generates the values of the cover. See §3, `lem:local-normal-form`, of *The
p-adic section conjecture* (6 October 2026). -/
theorem exists_valuation_eq_root (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] {P : Place k F} {t : F}
    (ht : P.ord t = 1) {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) {e : ℕ} (he : 0 < e)
    (hindex : ∀ n : ℕ, (∀ x ∈ E, ∃ a : K₀,
      V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n)
    {τ : Ω F} (hτ : τ ^ e = algebraMap F (Ω F) t) :
    (∃ x : E, V.valuation (x : Ω F) = V.valuation τ) ∧
      ∀ x : E, x ≠ 0 → ∃ n : ℤ, V.valuation (x : Ω F) = V.valuation τ ^ n := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at ht
    exact zero_ne_one ht
  obtain ⟨d, hdle, hdmul, ρ, hρ, hdρ⟩ := exists_order_of_finite hF hV E
  have hval {x : E} (hx : x ≠ 0) : V.valuation (x : Ω F) = V.valuation (ρ : Ω F) ^ d x :=
    valuation_eq_zpow_of_order V.valuation hdle hdmul hρ hdρ hx
  let T := algebraMap F K₀ t
  have hT : V.valuation (algebraMap F (Ω F) t) = V.valuation (ρ : Ω F) ^ d (algebraMap K₀ E T) :=
    hval (x := algebraMap K₀ E T)
      ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (algebraMap F K₀)).mpr ht0))
  have hT1 : V.valuation (algebraMap F (Ω F) t) < 1 :=
    valuation_lt_one_of_mem_maxSubmodule hV (.inr (by rw [ht]; exact Int.zero_lt_one))
  have hρ0 : 0 < V.valuation (ρ : Ω F) :=
    V.valuation.pos_iff.mpr fun h ↦ hρ (Subtype.ext h)
  have hρ1 : V.valuation (ρ : Ω F) < 1 :=
    (valuation_lt_one_iff_of_order V.valuation hdle hdmul hρ).mpr (by omega)
  have hd0 : 0 < d (algebraMap K₀ E T) := by
    by_contra! hn
    exact (hT ▸ hT1).not_ge (one_le_zpow_of_nonpos₀ hρ0 hρ1.le hn)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hd0.le
  rw [hm] at hT hd0
  have h1 : e ∣ m := (hindex m).mp fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp [show m ≠ 0 by omega]⟩
    refine ⟨T ^ d ⟨x, hx⟩, ?_⟩
    rw [show ((T ^ d ⟨x, hx⟩ : K₀) : Ω F) = algebraMap F (Ω F) t ^ d ⟨x, hx⟩ from
      map_zpow₀ (algebraMap K₀ (Ω F)) T _, map_zpow₀, hT, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, ← hval (x := ⟨x, hx⟩) fun h ↦ hx0 (congrArg Subtype.val h)]
  have h2 : m ∣ e := by
    obtain ⟨a, ha⟩ := (hindex e).mpr dvd_rfl ρ ρ.2
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact (pow_pos hρ0 e).ne' (by simpa using ha)
    obtain ⟨n, hn⟩ := exists_valuation_eq_zpow hF ht hV ha0
    rw [hn, hT, ← zpow_mul, ← zpow_natCast] at ha
    exact Int.natCast_dvd_natCast.mp ⟨n, zpow_right_injective₀ hρ0 hρ1.ne ha⟩
  have hτρ : V.valuation τ = V.valuation (ρ : Ω F) := by
    refine (pow_left_inj₀ zero_le zero_le he.ne').mp ?_
    rw [← map_pow, hτ, hT, Nat.dvd_antisymm h2 h1, zpow_natCast]
  exact ⟨⟨ρ, hτρ.symm⟩, fun x hx ↦ ⟨d x, by rw [hτρ, hval hx]⟩⟩

/-- Every nonzero function on the punctured line of the parameter divides one that is `1` at `V`,
because the parameter is a unit there. This clears denominators away from the chosen point in §3,
`lem:local-normal-form`, of *The p-adic section conjecture* (6 October 2026). -/
theorem exists_dvd_valuation_sub_one_lt (hF : IsCurveFunctionField k F) {P : Place k F} {t : F}
    (ht : P.ord t = 1) {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P)
    {r : collarRing B₀ (algebraMap F K₀ t)} (hr : r ≠ 0) :
    ∃ d : collarRing B₀ (algebraMap F K₀ t), r ∣ d ∧ V.valuation ((d : Ω F) - 1) < 1 := by
  let T := algebraMap F K₀ t
  have hT0 : T ≠ 0 := (_root_.map_ne_zero _).mpr <| by
    rintro rfl
    rw [P.ord_zero] at ht
    exact zero_ne_one ht
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp r.2.1
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hr (Subtype.ext (ha.symm.trans (map_zero _)))
  obtain ⟨n, hn⟩ := exists_valuation_eq_zpow hF ht hV ha0
  let u := collarUnit B₀ T hT0 ^ (-n)
  have hu : ((u : collarRing B₀ T) : Ω F) = algebraMap F (Ω F) t ^ (-n) := by
    have h := congrArg Units.val (map_zpow
      (Units.map (collarRing B₀ T).subtype.toMonoidHom) (collarUnit B₀ T hT0) (-n))
    rw [Units.val_zpow_eq_zpow_val] at h
    exact h
  have hr0 : V.valuation (r : Ω F) ≠ 0 :=
    (_root_.map_ne_zero _).mpr fun h ↦ hr (Subtype.ext h)
  have hn' : V.valuation (algebraMap F (Ω F) t) ^ n = V.valuation (r : Ω F) :=
    hn.symm.trans (congrArg V.valuation ha)
  have hy : V.valuation ((r * u : collarRing B₀ T) : Ω F) = 1 := by
    rw [Subring.coe_mul, hu, map_mul, map_zpow₀, zpow_neg, hn', mul_inv_cancel₀ hr0]
  obtain ⟨c, hc⟩ := exists_constant_sub_lt hF hV hy.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [ZeroMemClass.coe_zero, sub_zero, hy] at hc
    exact hc.false
  let c' : collarRing B₀ T := ⟨((c⁻¹ : Kbar k F) : Ω F),
    IntermediateField.algebraMap_mem B₀ ⟨_, IntermediateField.subset_adjoin F _ (c⁻¹).2⟩,
    fun _ _ hW _ ↦ coe_mem_of_liesOver hW _⟩
  refine ⟨r * u * c', by rw [mul_assoc]; exact dvd_mul_right _ _, ?_⟩
  have hc0' : (c : Ω F) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
  have : ((r * u * c' : collarRing B₀ T) : Ω F) - 1 =
      (((r * u : collarRing B₀ T) : Ω F) - c) * (c : Ω F)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hc0']
    rfl
  rwa [this, map_mul, map_inv₀, valuation_constant hV hc0, inv_one, mul_one]

/-- Regularity where both `T` and `T⁻¹` are finite is regularity where `T + T⁻¹` is finite. -/
private theorem regularRing_pair {K L : Type} [Field K] [Field L] [Algebra K L] (T : L) :
    regularRing K {T, T⁻¹} = regularRing K {T + T⁻¹} := by
  ext x
  rw [mem_regularRing_iff, mem_regularRing_iff]
  refine forall_congr' fun P ↦ imp_congr_left ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨fun h ↦ add_mem h.1 h.2, fun h ↦ ?_⟩
  rcases P.1.mem_or_inv_mem T with hT | hT
  · exact ⟨hT, by simpa using sub_mem h hT⟩
  · exact ⟨by simpa using sub_mem h hT, hT⟩

/-- Rings isomorphic to those of the regular functions where `T` and `T⁻¹` are finite, on a curve
and on a finite cover of it, have the expected fraction fields, and the second is finite over the
first. -/
private theorem finite_of_ringEquiv_regularRing {K X E R O : Type} [Field K] [CharZero K] [Field X]
    [Algebra K X] [WeilCurves.FunctionField.IsFunctionField K X] [Field E] [Algebra X E]
    [FiniteDimensional X E] {T : X} (hT : Transcendental K (T + T⁻¹)) [CommRing R] [CommRing O]
    [Algebra R X] [Algebra R O] (g : R ≃+* regularRing K {T, T⁻¹})
    (hg : ∀ x, algebraMap R X x = g x) (f : O ≃+* integralClosure (regularRing K {T, T⁻¹}) E)
    (hf : ∀ x, ((f (algebraMap R O x) : integralClosure (regularRing K {T, T⁻¹}) E) : E) =
      algebraMap X E (g x)) :
    IsFractionRing R X ∧ Module.Finite R O ∧ ∀ x : E, ∃ r : R, r ≠ 0 ∧ ∃ y : O,
      ((f y : integralClosure (regularRing K {T, T⁻¹}) E) : E) =
        algebraMap X E (algebraMap R X r) * x := by
  have : CharZero X := charZero_of_injective_algebraMap (algebraMap K X).injective
  have : Fact (Transcendental K (T + T⁻¹)) := ⟨hT⟩
  revert g f
  rw [regularRing_pair]
  intro g hg f hf
  have : IsDedekindDomain (regularRing K {T + T⁻¹}) :=
    inferInstanceAs (IsDedekindDomain (chartRing K (T + T⁻¹)))
  have : IsFractionRing (regularRing K {T + T⁻¹}) X :=
    inferInstanceAs (IsFractionRing (chartRing K (T + T⁻¹)) X)
  have : Module.Finite (regularRing K {T + T⁻¹}) (integralClosure (regularRing K {T + T⁻¹}) E) :=
    IsIntegralClosure.finite _ X E _
  refine ⟨.of_ringEquiv_left g hg, .of_equiv_equiv g.symm f.symm (RingHom.ext fun x ↦ ?_),
    fun x ↦ ?_⟩
  · refine f.injective (Subtype.ext ?_)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, hf, RingEquiv.apply_symm_apply]
    rfl
  · have : Algebra.IsAlgebraic (regularRing K {T + T⁻¹}) E :=
      (IsFractionRing.comap_isAlgebraic_iff (K := X)).mpr inferInstance
    obtain ⟨r, hr, hrx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := regularRing K {T + T⁻¹})
      x).exists_integral_multiple
    refine ⟨g.symm r, by simpa using hr, f.symm ⟨r • x, hrx⟩, ?_⟩
    rw [f.apply_symm_apply, hg, g.apply_symm_apply]
    exact Algebra.smul_def r x

/-- **Pointed algebraic neighbourhood of a branch.** Let `V` be a prolongation of a simple zero of
`t`, and `E` a finite Galois cover of index `e` at `V`. On the punctured line of `t` there are a
polynomial `G` with coefficients regular at `V` and a simple root `0` there, and a function `d₀`
with value `1` at `V`, such that the cover is a product of copies of `X ^ e = t` after adjoining a
root of `G` and inverting `d₀`. See §3, `lem:local-normal-form`, of *The p-adic section conjecture*
(6 October 2026). -/
theorem exists_pointed_collar_presentation (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] [IsGalois K₀ E] {P : Place k F}
    {t : F} (ht : P.ord t = 1) {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) {e : ℕ}
    (he : 0 < e) (hindex : ∀ n : ℕ, (∀ x ∈ E, ∃ a : K₀,
      V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n)
    (j : collarRing B₀ (algebraMap F K₀ t) →+* collarRing E (algebraMap F K₀ t))
    (hj : ∀ x, (j x : Ω F) = x) :
    let T := algebraMap F K₀ t
    let R := collarRing B₀ T
    let S := V.toSubring.comap R.subtype
    ∃ (s : ℕ) (G : S[X]) (d₀ : S), V.valuation ((G.coeff 0 : R) : Ω F) < 1 ∧
      V.valuation (((G.coeff 1 : R) : Ω F) - 1) < 1 ∧ V.valuation (((d₀ : R) : Ω F) - 1) < 1 ∧
      ∀ (hT : T ≠ 0) (H : R[X]) (d : AdjoinRoot H), H = G.map S.subtype →
        d = AdjoinRoot.of H d₀ → ∀ (B : Type) [CommRing B] [Algebra (AdjoinRoot H) B]
          [IsLocalization.Away d B] [Algebra R B] [IsScalarTower R (AdjoinRoot H) B],
          letI := j.toAlgebra
          Nonempty (B ⊗[R] collarRing E T ≃ₐ[B] (Fin s →
            AdjoinRoot ((X : B[X]) ^ e - C (algebraMap R B (collarUnit B₀ T hT : R))))) := by
  intro T R S
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at ht
    exact zero_ne_one ht
  have hT0 : T ≠ 0 := (_root_.map_ne_zero _).mpr ht0
  have hT0' : (T : Ω F) ≠ 0 := fun h ↦ hT0 (Subtype.ext h)
  have hT1 : V.valuation (T : Ω F) < 1 :=
    valuation_lt_one_of_mem_maxSubmodule hV (.inr (by rw [ht]; exact Int.zero_lt_one))
  have : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap (Kbar k F) K₀).injective
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  -- `T` and `T + T⁻¹` are not constant: they have a zero and a pole at `V`.
  have htr {x : K₀} (hx : (x : Ω F) ∉ Kbar k F) : Transcendental (Kbar k F) x :=
    (transcendental_algebraMap_iff (algebraMap K₀ (Ω F)).injective).mp
      (transcendental_of_notMem_Kbar hx)
  have : Fact (Transcendental (Kbar k F) T) := ⟨htr (algebraMap_notMem_Kbar_of_ord_eq_one hF ht)⟩
  have hTinv : Transcendental (Kbar k F) (T + T⁻¹) := htr fun h ↦ by
    have h1 : V.valuation ((T : Ω F) + (T : Ω F)⁻¹) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (coe_mem_of_liesOver hV ⟨_, h⟩)
    have h2 := V.valuation.map_sub_le h1 hT1.le
    rw [add_sub_cancel_left, map_inv₀, inv_le_one₀ (V.valuation.pos_iff.mpr hT0')] at h2
    exact h2.not_gt hT1
  -- The curve where `T` is finite contains the punctured line and the point `V`.
  let A := chartRing (Kbar k F) T
  have hA {P' : Place k F} {W : ValuationSubring (Ω F)} (hW : LiesOver k F W P')
      (h : W.valuation (T : Ω F) ≤ 1) (a : A) : ((a : K₀) : Ω F) ∈ W :=
    WeilCurves.FunctionField.mem_of_mem_chartRing (W.comap (algebraMap K₀ (Ω F)))
      (fun c ↦ coe_mem_of_liesOver hW c) ((W.valuation_le_one_iff _).mp h) a.2
  let f₀ : A →+* R := ((algebraMap K₀ (Ω F)).comp (algebraMap A K₀)).codRestrict R fun a ↦
    ⟨IntermediateField.algebraMap_mem B₀ (a : K₀), fun _ _ hW h ↦ hA hW h.le a⟩
  let f : A →+* S := f₀.codRestrict S fun a ↦ hA hV hT1.le a
  let O := collarRing E T
  let : Algebra A R := f₀.toAlgebra
  let : Algebra R K₀ := (R.subtype.codRestrict K₀ fun x ↦ by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2.1
    exact show (x : Ω F) ∈ K₀ from hy ▸ y.2).toAlgebra
  let : Algebra R O := j.toAlgebra
  let : Algebra O E := (O.subtype.codRestrict E fun x ↦ x.2.1).toAlgebra
  let : Algebra R E := ((algebraMap K₀ E).comp (algebraMap R K₀)).toAlgebra
  have : IsScalarTower A R K₀ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R K₀ E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R O E := .of_algebraMap_eq fun x ↦ Subtype.ext (hj x).symm
  obtain ⟨g₀, hg₀⟩ := exists_collarRing_bot_equiv hF hT0
  obtain ⟨g₁, hg₁⟩ := exists_collarRing_equiv hF hT0 E
  obtain ⟨_, _, hfrac⟩ := finite_of_ringEquiv_regularRing hTinv g₀
    (fun x ↦ Subtype.ext (hg₀ x).symm) g₁
    (fun x ↦ Subtype.ext ((hg₁ _).trans ((hj x).trans (hg₀ x).symm)))
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (T : Ω F) he
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    exact hT0' (hτ.symm.trans (zero_pow he.ne'))
  have hτ1 : V.valuation τ < 1 := by
    rwa [← pow_lt_one_iff_of_nonneg zero_le he.ne', ← map_pow, hτ]
  obtain ⟨hE', hE⟩ := exists_valuation_eq_root hF E ht hV he hindex hτ
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  obtain ⟨s, G, r, h0, h1, hr, h⟩ := exists_pointed_presentation (A := A) (R := R) (K := K₀)
    (O := O) (E := E) (L := Ω F) (ϖ := collarUnit B₀ T hT0)
    (fun x y h ↦ Subtype.ext (congrArg (algebraMap E (Ω F)) h))
    (fun x ↦ by
      obtain ⟨r, hr, y, hy⟩ := hfrac x
      exact ⟨r, hr, y, (Subtype.ext (hg₁ y).symm).trans hy⟩)
    (isGeometricPoint_chartRing hF hV hT1.le) he hτ hτ0 hτ1
    (fun a ha ↦ exists_valuation_eq_zpow hF ht hV ha) hE hE'
  obtain ⟨d, hrd, hd⟩ := exists_dvd_valuation_sub_one_lt hF ht hV hr
  have hd1 : V.valuation (d : Ω F) = 1 := by simpa using V.valuation.map_one_add_of_lt hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd1
  refine ⟨s, G.map f, ⟨d, (V.valuation_le_one_iff _).mp hd1.le⟩, ?_, ?_, hd, ?_⟩
  · rw [coeff_map]
    exact h0
  · rw [coeff_map]
    exact h1
  · intro hT H D hH hD B _ _ _ _ _
    exact h d hd0 hrd H D (hH.trans (Polynomial.map_map ..)) hD B

end SectionConjecture.Phase2
