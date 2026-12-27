import SectionConjecture.Phase2.BranchPlaces
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Phase2.Patching.System
import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Standard.ValuationUltralimit

/-!
# Choosing branch disks

In §3 of *The p-adic section conjecture* (6 October 2026), a branch disk must
isolate a single geometric zero of the parameter. We construct its defining function
by the Chinese remainder theorem on the affine chart of the parameter. We also
compute the horizontal index at the chosen point and show that the depths of
branch disks over a fixed place can be chosen uniformly.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open _root_.ValuationSubring

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))
local notation "B₀" => (⊥ : IntermediateField K₀ (Ω F))

private theorem index_order_one {A : Type*} [Field A] {o : A → ℤ}
    (hmul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) : o 1 = 0 := by
  have h := hmul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private theorem index_order_zpow {A : Type*} [Field A] {o : A → ℤ}
    (hmul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {a : A} (ha : a ≠ 0) (m : ℤ) : o (a ^ m) = m * o a := by
  let f : Aˣ →* Multiplicative ℤ :=
    { toFun := fun x => Multiplicative.ofAdd (o x)
      map_one' := congrArg Multiplicative.ofAdd (index_order_one hmul)
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (hmul x y x.ne_zero y.ne_zero) }
  have he := congrArg Multiplicative.toAdd (map_zpow f (Units.mk0 a ha) m)
  rw [Int.toAdd_zpow, mul_comm] at he
  change o (↑(Units.mk0 a ha ^ m) : A) = m * o a at he
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using he

private theorem index_order_pow {A : Type*} [Field A] {o : A → ℤ}
    (hmul : ∀ a b : A, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b)
    {a : A} (ha : a ≠ 0) (m : ℕ) : o (a ^ m) = (m : ℤ) * o a := by
  simpa only [zpow_natCast] using index_order_zpow hmul ha (m : ℤ)

/-- At each prolongation over `P`, the order in `E` of a base uniformizer generates the
ideal of powers that send all values in `E` to base values. This computes the horizontal
index in §3 (`lem:horizontal-closure`) of *The p-adic section conjecture*. -/
theorem exists_horizontal_index_at [CharZero k] (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E]
    {P : Place k F} {V : ValuationSubring (Ω F)} (hV : LiesOver k F V P) :
    ∃ e : ℕ, 0 < e ∧ ∀ n : ℕ,
      (∀ x ∈ E, ∃ a : K₀, V.valuation x ^ n = V.valuation (a : Ω F)) ↔ e ∣ n := by
  obtain ⟨o, hole, homul, π, hπ, hoπ⟩ := exists_order_geometricBase hF hV
  obtain ⟨d, hdle, hdmul, ρ, hρ, hdρ⟩ := exists_order_of_finite hF hV E
  have hmap (a : K₀) (ha : a ≠ 0) : algebraMap K₀ E a ≠ 0 :=
    (_root_.map_ne_zero _).mpr ha
  have hpos : 0 < d (algebraMap K₀ E π) := by
    by_contra! hne
    have hvle := (hdle 1 (algebraMap K₀ E π) one_ne_zero (hmap π hπ)).mpr
      (by rwa [index_order_one hdmul])
    have ho := (hole 1 π one_ne_zero hπ).mp hvle
    rw [hoπ, index_order_one homul] at ho
    omega
  let e := (d (algebraMap K₀ E π)).toNat
  have hdπ : d (algebraMap K₀ E π) = (e : ℤ) := (Int.toNat_of_nonneg hpos.le).symm
  have heq (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
      V.valuation (a : Ω F) = V.valuation (b : Ω F) ↔ d a = d b := by
    rw [le_antisymm_iff, le_antisymm_iff, hdle a b ha hb, hdle b a hb ha, and_comm]
  have hbase (a : K₀) (ha : a ≠ 0) : d (algebraMap K₀ E a) = (e : ℤ) * o a := by
    let b := π ^ o a
    have hb : b ≠ 0 := zpow_ne_zero _ hπ
    have hob : o b = o a := by
      rw [show b = π ^ o a from rfl, index_order_zpow homul hπ, hoπ, mul_one]
    have hval : V.valuation (a : Ω F) = V.valuation (b : Ω F) :=
      le_antisymm ((hole a b ha hb).mpr hob.le) ((hole b a hb ha).mpr hob.ge)
    have heq' := (heq (algebraMap K₀ E a) (algebraMap K₀ E b) (hmap a ha) (hmap b hb)).mp hval
    rw [show b = π ^ o a from rfl, map_zpow₀, index_order_zpow hdmul (hmap π hπ), hdπ,
      mul_comm] at heq'
    exact heq'
  refine ⟨e, by omega, fun n => ⟨?_, ?_⟩⟩
  · intro hn
    obtain ⟨a, ha⟩ := hn (ρ : Ω F) ρ.property
    have hρ' : (ρ : Ω F) ≠ 0 := fun h => hρ (Subtype.ext h)
    have ha' : a ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero n ((_root_.map_ne_zero V.valuation).mpr hρ')) (by simpa using ha)
    have heq' := (heq (ρ ^ n) (algebraMap K₀ E a) (pow_ne_zero n hρ) (hmap a ha')).mp
      (by
        change V.valuation (((ρ ^ n : E) : Ω F)) = V.valuation (a : Ω F)
        simpa only [IntermediateField.coe_pow, map_pow] using ha)
    rw [index_order_pow hdmul hρ, hdρ, mul_one, hbase a ha'] at heq'
    exact Int.natCast_dvd_natCast.mp ⟨o a, heq'⟩
  · rintro ⟨m, hm⟩ x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · cases n with
      | zero => exact ⟨1, by simp⟩
      | succ n => exact ⟨0, by simp⟩
    let b : E := ⟨x, hx⟩
    have hb : b ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    let a : K₀ := π ^ ((m : ℤ) * d b)
    have ha : a ≠ 0 := zpow_ne_zero _ hπ
    refine ⟨a, ?_⟩
    rw [← map_pow]
    change V.valuation (((b ^ n : E) : Ω F)) = V.valuation ((algebraMap K₀ E a : E) : Ω F)
    apply (heq (b ^ n) (algebraMap K₀ E a) (pow_ne_zero n hb) (hmap a ha)).mpr
    rw [index_order_pow hdmul hb, hbase a ha, show a = π ^ ((m : ℤ) * d b) from rfl,
      index_order_zpow homul hπ, hoπ, mul_one, hm, Nat.cast_mul, mul_assoc]

open Filter Standard.DecompositionFieldLimit in
/-- Uniform shrinking in §3, `lem:local-normal-form` of *The p-adic section conjecture*.
The valuations over a fixed place are compact for the topology of pointwise membership.
A test `V.valuation (u i) < 1` at a limit valuation persists along the ultrafilter, so
a single depth suffices for any family of conclusions preserved by shrinking. -/
theorem exists_uniform_branch_depth
    (P : Place k F) {ι : Type} (u : ι → Ω F) (R : ι → ℕ → Prop)
    (hmono : ∀ i, Monotone (R i))
    (h : ∀ V : ValuationSubring (Ω F), LiesOver k F V P →
      ∃ i M, V.valuation (u i) < 1 ∧ R i M) :
    ∃ M, ∀ V : ValuationSubring (Ω F), LiesOver k F V P →
      ∃ i, V.valuation (u i) < 1 ∧ R i M := by
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose Z hZ hbad using hn
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let V := ultralimit U Z
  have hV : LiesOver k F V P := by
    intro x
    change (∀ᶠ n in U, algebraMap F (Ω F) x ∈ Z n) ↔ _
    simp only [hZ _ x, eventually_const]
  obtain ⟨i, M, hi, hM⟩ := h V hV
  have hsmall : ∀ᶠ n in U, (Z n).valuation (u i) < 1 := by
    by_cases hz : u i = 0
    · simp [hz]
    have hlt (W : ValuationSubring (Ω F)) : W.valuation (u i) < 1 ↔ (u i)⁻¹ ∉ W := by
      rw [← W.valuation_le_one_iff, map_inv₀, inv_le_one₀ (W.valuation.pos_iff.mpr hz), not_le]
    simp only [hlt, Ultrafilter.eventually_not]
    exact (hlt V).mp hi
  have hlarge : ∀ᶠ n in U, M ≤ n := (eventually_ge_atTop M).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hn, hMn⟩ := (hsmall.and hlarge).exists
  exact hbad n i ⟨hn, hmono i hMn hM⟩

open IsDedekindDomain
open WeilCurves.FunctionField (chartRing ne_zero_of_transcendental)

attribute [local instance] constantsAlgebra isScalarTower_constants

/-- A function regular away from the poles of the parameter can be chosen to vanish at the
selected geometric point and to reduce to one at all other zeros of the parameter. This selects
the branch disk in *The p-adic section conjecture*, §3 (`lem:local-normal-form`). -/
theorem exists_branch_selector [CharZero k] (hF : IsCurveFunctionField k F)
    {P : Place k F} {t : F} (ht : P.ord t = 1) {V : ValuationSubring (Ω F)}
    (hV : LiesOver k F V P) :
    ∃ u : collarRing B₀ (algebraMap F K₀ t), V.valuation (u : Ω F) < 1 ∧
      ∀ (P' : Place k F) (V' : ValuationSubring (Ω F)), LiesOver k F V' P' →
        V'.valuation ((algebraMap F K₀ t : K₀) : Ω F) < 1 →
        V'.comap (algebraMap K₀ (Ω F)) ≠ V.comap (algebraMap K₀ (Ω F)) →
        V'.valuation ((u : Ω F) - 1) < 1 := by
  classical
  let T := algebraMap F K₀ t
  let G := WeilCurves.FunctionField.Place (Kbar k F) K₀
  let g := algebraMap K₀ (Ω F)
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  have hTr : Transcendental (Kbar k F) T :=
    (transcendental_algebraMap_iff g.injective).mp
      (transcendental_of_notMem_Kbar (algebraMap_notMem_Kbar_of_ord_eq_one hF ht))
  have : Fact (Transcendental (Kbar k F) T) := ⟨hTr⟩
  have hT0 := ne_zero_of_transcendental hTr
  have hnonunit (W : ValuationSubring (Ω F)) (a : K₀) :
      a ∈ (W.comap g).nonunits ↔ W.valuation (g a) < 1 := by
    rw [ValuationSubring.mem_nonunits_iff_or, ← W.mem_nonunits_iff,
      ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, ← map_inv₀,
      map_eq_zero_iff g g.injective]
  let Z := {Q : G // T ∈ Q.val.nonunits}
  have hZ : Finite Z :=
    (WeilCurves.FunctionField.Place.finite_setOf_ord_pos (k := Kbar k F) T).subset
      (fun Q hQ => Q.ord_pos_iff.mpr ⟨hT0, hQ⟩)
  obtain ⟨Q₀, hQ₀⟩ := exists_place_of_liesOver (L := K₀) hV
  have hTv : V.valuation (g T) < 1 :=
    valuation_lt_one_of_mem_maxSubmodule hV (.inr (by rw [ht]; exact Int.zero_lt_one))
  let z₀ : Z := ⟨Q₀, hQ₀ ▸ (hnonunit V T).mpr hTv⟩
  let A := chartRing (Kbar k F) T
  have hmem (z : Z) : T ∈ z.val.val := z.val.val.nonunits_subset z.property
  let q (z : Z) : HeightOneSpectrum A := z.val.toChart T (hmem z)
  have hq : Function.Injective q := by
    intro z z' e
    apply Subtype.ext
    have he := congrArg (WeilCurves.FunctionField.Place.ofChart (k := Kbar k F) T) e
    change WeilCurves.FunctionField.Place.ofChart T (z.val.toChart T (hmem z)) =
      WeilCurves.FunctionField.Place.ofChart T (z'.val.toChart T (hmem z')) at he
    simpa only [WeilCurves.FunctionField.Place.ofChart_toChart] using he
  let f (z : Z) : A := if z = z₀ then 0 else 1
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun z : Z => (q z).asIdeal)
    (fun z z' h => (q z).isCoprime_of_ne (q z') (hq.ne h)) f
  have hxz (z : Z) : ((x - f z : A) : K₀) ∈ z.val.val.nonunits :=
    (z.val.mem_toChart_iff T (hmem z)).mp (hx z)
  have hxreg (P' : Place k F) (W : ValuationSubring (Ω F)) (hW : LiesOver k F W P')
      (hTW : W.valuation (g T) = 1) : g (x : K₀) ∈ W := by
    obtain ⟨Q, hQ⟩ := exists_place_of_liesOver (L := K₀) hW
    have hTQ : T ∈ Q.val := by
      rw [← hQ, ValuationSubring.mem_comap]
      exact (W.valuation_le_one_iff _).mp hTW.le
    change (x : K₀) ∈ W.comap g
    rw [hQ]
    exact Q.algebraMap_chartRing_mem T hTQ x
  let u : collarRing B₀ T := ⟨g x, IntermediateField.algebraMap_mem B₀ (x : K₀), hxreg⟩
  refine ⟨u, (hnonunit V (x : K₀)).mp ?_, ?_⟩
  · rw [hQ₀]
    simpa [f] using hxz z₀
  · intro P' V' hV' hT' hne
    obtain ⟨Q', hQ'⟩ := exists_place_of_liesOver (L := K₀) hV'
    let z' : Z := ⟨Q', hQ' ▸ (hnonunit V' T).mpr hT'⟩
    have hz' : z' ≠ z₀ := fun h =>
      hne (hQ'.trans ((congrArg (fun z : Z => z.val.val) h).trans hQ₀.symm))
    have hsub : (x : K₀) - 1 ∈ (V'.comap g).nonunits := by
      rw [hQ']
      simpa [f, hz'] using hxz z'
    have huv := (hnonunit V' ((x : K₀) - 1)).mp hsub
    simpa [u, map_sub] using huv

end SectionConjecture.Phase2
