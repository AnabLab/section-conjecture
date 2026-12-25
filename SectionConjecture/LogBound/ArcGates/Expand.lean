import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Radical

/-!
# Expanding a frame in the displacement of the moving coordinate

The arc gates of `pocode.tex` §18.6 (Lemma 23.1, `lem:cost4`) move the coordinate `w₀` between
centres that are values, not variables: `2`, `w_mid = 1 + θ - t` and `1`. Their Taylor gates
([S] eq:energy-gate, eq:energy-reexpand) need the frame at `α(1 + y)` as a power series in the
displacement `y`, with coefficients that are Puiseux series in the remaining variables.

Here `y` is the extra variable `none` of `Option L`. After the substitution `w₀ = α(1+y)` a
frame entry lives in `Puiseux (Option L) K`, with no negative powers of `y`. Then

* `ySlice k F` is the coefficient of `y^k`, a series in `L`;
* `yExpand F = ∑ₙ ySlice n F · Yⁿ` is a power series over `Puiseux L K`. It is additive, and
  multiplicative on series without negative powers of `y` (`yExpand_mul`, `map_yExpand_mul`).
  So inverse frames give inverse expansions, as `ScalarGates.taylorGate_trans` needs.
* `quote_ySlice`, `quote_yExpand`: the `y^k` coefficient costs the offset plus the slope at `y`
  times `k` (plus the pole at `y`), with the same slopes and poles in `L`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open HahnSeries Filter

variable {L K : Type} [Field K]

/-! ### Exponents -/

/-- The exponent with `k` at the displacement `y = none` and `i` at the variables of `L`. -/
def withY (k : ℤ) (i : L → ℤ) : Option L → ℤ := fun o => o.elim k i

@[simp] theorem withY_none (k : ℤ) (i : L → ℤ) : withY k i none = k := rfl

@[simp] theorem withY_some (k : ℤ) (i : L → ℤ) (j : L) : withY k i (some j) = i j := rfl

theorem withY_le_withY {k : ℤ} {i i' : L → ℤ} : withY k i ≤ withY k i' ↔ i ≤ i' :=
  ⟨fun h j => h (some j), fun h o => by
    cases o with
    | none => exact le_rfl
    | some j => exact h j⟩

theorem withY_inj {k k' : ℤ} {i i' : L → ℤ} :
    withY k i = withY k' i' ↔ k = k' ∧ i = i' :=
  ⟨fun h => ⟨congrFun h none, funext fun j => congrFun h (some j)⟩,
    fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem withY_injective (k : ℤ) : Function.Injective (withY (L := L) k) :=
  fun _ _ h => (withY_inj.mp h).2

theorem withY_zero : withY 0 (0 : L → ℤ) = 0 := by
  funext o
  cases o <;> rfl

theorem withY_eq_zero {k : ℤ} {i : L → ℤ} : withY k i = 0 ↔ k = 0 ∧ i = 0 := by
  rw [← withY_zero, withY_inj]

theorem withY_sub (k k' : ℤ) (i i' : L → ℤ) :
    withY (k - k') (i - i') = withY k i - withY k' i' := by
  funext o
  cases o <;> rfl

theorem withY_add (k k' : ℤ) (i i' : L → ℤ) :
    withY (k + k') (i + i') = withY k i + withY k' i' := by
  funext o
  cases o <;> rfl

theorem eq_withY (x : Option L → ℤ) : x = withY (x none) (fun j => x (some j)) := by
  funext o
  cases o <;> rfl

/-! ### Slices and the expansion -/

/-- The coefficient of `y^k`. -/
def ySlice (k : ℤ) (F : Puiseux (Option L) K) : Puiseux L K where
  coeff i := F.coeff (withY k i)
  isPWO_support' := by
    have hF := F.isPWO_support
    unfold Set.IsPWO at hF ⊢
    rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hF ⊢
    intro f hf
    obtain ⟨m, n, hmn, hle⟩ := hF (fun n => withY k (f n)) hf
    exact ⟨m, n, hmn, withY_le_withY.mp hle⟩

@[simp] theorem ySlice_coeff (k : ℤ) (F : Puiseux (Option L) K) (i : L → ℤ) :
    (ySlice k F).coeff i = F.coeff (withY k i) := rfl

/-- The expansion in powers of the displacement `y`. -/
def yExpand : Puiseux (Option L) K →+ PowerSeries (Puiseux L K) where
  toFun F := PowerSeries.mk fun n => ySlice n F
  map_zero' := by
    ext n i
    simp
  map_add' F G := by
    ext n i
    simp

theorem coeff_yExpand (F : Puiseux (Option L) K) (n : ℕ) :
    PowerSeries.coeff n (yExpand F) = ySlice n F :=
  PowerSeries.coeff_mk (R := Puiseux L K) n fun n : ℕ => ySlice n F

theorem yExpand_one : yExpand (1 : Puiseux (Option L) K) = 1 := by
  ext n i
  rw [coeff_yExpand, ySlice_coeff, HahnSeries.coeff_one, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, ↓reduceIte, HahnSeries.coeff_one]
    split_ifs <;> simp_all [withY_eq_zero]
  · simp only [hn, ↓reduceIte, HahnSeries.coeff_zero]
    split_ifs with h1
    · exact absurd (withY_eq_zero.mp h1).1 (by exact_mod_cast hn)
    · rfl

theorem yExpand_C (x : K) : yExpand (C x : Puiseux (Option L) K) = PowerSeries.C (C x) := by
  ext n i
  rw [coeff_yExpand, ySlice_coeff, C_apply, HahnSeries.coeff_single, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, ↓reduceIte, C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp_all [withY_eq_zero]
  · simp only [hn, ↓reduceIte, HahnSeries.coeff_zero]
    split_ifs with h1
    · exact absurd (withY_eq_zero.mp h1).1 (by exact_mod_cast hn)
    · rfl

/-- No negative powers of the displacement. -/
def YNonneg (F : Puiseux (Option L) K) : Prop := ∀ i ∈ F.support, 0 ≤ i none

theorem yNonneg_of_aground {F : Puiseux (Option L) K} (hF : Aground F) : YNonneg F :=
  fun i hi => hF i hi none

/-- The expansion is multiplicative on series without negative powers of `y`. -/
theorem yExpand_mul {F G : Puiseux (Option L) K} (hF : YNonneg F) (hG : YNonneg G) :
    yExpand (F * G) = yExpand F * yExpand G := by
  classical
  ext n i
  rw [PowerSeries.coeff_mul, coeff_yExpand, ySlice_coeff, HahnSeries.coeff_sum]
  simp_rw [coeff_yExpand]
  set AD := Finset.HasAntidiagonal.antidiagonal n
  -- one finite set of `L`-exponents that serves every slice product
  obtain ⟨s, hs⟩ := ((eventually_all_finset AD).mpr fun p _ =>
    eventually_conv (ySlice p.1 F) (ySlice p.2 G) i).exists
  set T := (AD ×ˢ s).image fun q => withY (q.1.1 : ℤ) q.2
  obtain ⟨S, hS, hTS⟩ :=
    ((eventually_conv F G (withY n i)).and (eventually_ge_atTop T)).exists
  -- the right side as a sum over `T`
  have hR : ∑ p ∈ AD, (ySlice p.1 F * ySlice p.2 G).coeff i =
      ∑ x ∈ T, F.coeff x * G.coeff (withY n i - x) := by
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(hs p hp).2]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [ySlice_coeff, ySlice_coeff]
      congr 2
      rw [← withY_sub]
      congr 1
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
    · intro q hq q' hq' h
      obtain ⟨h1, h2⟩ := withY_inj.mp h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.HasAntidiagonal.mem_antidiagonal, AD] at hq hq'
      have e1 : q.1.1 = q'.1.1 := by exact_mod_cast h1
      have e2 : q.1.2 = q'.1.2 := by omega
      exact Prod.ext (Prod.ext e1 e2) h2
  rw [hR, hS.2]
  refine (Finset.sum_subset hTS fun x hxS hxT => ?_).symm
  by_contra hne
  have hFx : F.coeff x ≠ 0 := left_ne_zero_of_mul hne
  have hGx : G.coeff (withY n i - x) ≠ 0 := right_ne_zero_of_mul hne
  have h0 : 0 ≤ x none := hF x hFx
  have h1 : 0 ≤ (withY n i - x) none := hG _ hGx
  simp only [Pi.sub_apply, withY_none] at h1
  set k := (x none).toNat
  have hk : (k : ℤ) = x none := Int.toNat_of_nonneg h0
  have hkn : k ≤ n := by omega
  set j : L → ℤ := fun l => x (some l)
  have hx : x = withY (k : ℤ) j := by rw [hk]; exact eq_withY x
  have hp : (k, n - k) ∈ AD := Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  have hj : j ∈ s := by
    refine (hs _ hp).1 j ?_ ?_
    · rw [HahnSeries.mem_support, ySlice_coeff, ← hx]
      exact hFx
    · rw [HahnSeries.mem_support, ySlice_coeff]
      convert hGx using 2
      rw [hx, ← withY_sub]
      congr 1
      push_cast [hkn]
      ring
  exact hxT (Finset.mem_image.mpr ⟨((k, n - k), j), Finset.mem_product.mpr ⟨hp, hj⟩, hx.symm⟩)

variable {X Y Z : Type}

theorem map_yExpand_mul [Fintype Y] {M : Matrix X Y (Puiseux (Option L) K)}
    {M' : Matrix Y Z (Puiseux (Option L) K)}
    (hM : ∀ x y, YNonneg (M x y)) (hM' : ∀ y z, YNonneg (M' y z)) :
    (M * M').map yExpand = M.map yExpand * M'.map yExpand := by
  ext x z
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, yExpand_mul (hM _ _) (hM' _ _)]

theorem map_yExpand_one [DecidableEq X] :
    (1 : Matrix X X (Puiseux (Option L) K)).map yExpand = 1 :=
  Matrix.map_one _ (map_zero _) yExpand_one

/-- Inverse matrices without negative powers of `y` have inverse expansions. -/
theorem map_yExpand_mul_eq_one [Fintype X] [DecidableEq X]
    {M M' : Matrix X X (Puiseux (Option L) K)}
    (hM : ∀ x y, YNonneg (M x y)) (hM' : ∀ y z, YNonneg (M' y z)) (h : M * M' = 1) :
    M.map yExpand * M'.map yExpand = 1 := by
  rw [← map_yExpand_mul hM hM', h, map_yExpand_one]

theorem map_yExpand_coeff (M : Matrix X Y (Puiseux (Option L) K)) (n : ℕ) :
    (M.map yExpand).map (PowerSeries.coeff n) = M.map (ySlice n) := by
  ext x y
  simp [coeff_yExpand]

/-! ### Costs -/

variable [Fintype L] [Fintype X] [Fintype Y]
  {e : Option L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v} {h : Option L → ℝ}
  {m : Option L → ℤ} {b : ℝ} {M : Matrix X Y (Puiseux (Option L) K)}

omit [Fintype L] [Fintype X] [Fintype Y] in
theorem coeffM_map_ySlice (M : Matrix X Y (Puiseux (Option L) K)) (k : ℤ) (i : L → ℤ) :
    coeffM (M.map (ySlice k)) i = coeffM M (withY k i) := rfl

omit [Fintype X] [Fintype Y] in
theorem depth_withY (e : Option L → ℕ+) (h : Option L → ℝ) (m : Option L → ℤ) (k : ℤ)
    (i : L → ℤ) :
    depth e h (withY k i + m) = h none / (e none : ℕ) * (k + m none) +
      depth (fun j => e (some j)) (fun j => h (some j)) (i + fun j => m (some j)) := by
  simp only [depth, Fintype.sum_option, Pi.add_apply, withY_none, withY_some, Int.cast_add]

/-- The coefficient of `y^k` costs the offset plus the slope at `y` times `k + m_y`. -/
theorem quote_ySlice (H : Quote e v σ h m b M) (k : ℤ) :
    Quote (fun j => e (some j)) v σ (fun j => h (some j)) (fun j => m (some j))
      (b + h none / (e none : ℕ) * (k + m none)) (M.map (ySlice k)) where
  pole := by
    intro i hi j
    have := H.pole (withY k i) hi (some j)
    simpa using this
  bulk := by
    have hcost : ∀ i, fiberCost (fun j => e (some j)) (fun j => m (some j)) v σ
        (fun j => h (some j)) (M.map (ArcGates.ySlice k)) i =
          fiberCost e m v σ h M (withY k i) * exp (h none / (e none : ℕ) * (k + m none)) := by
      intro i
      rw [fiberCost, fiberCost, depth_withY, coeffM_map_ySlice, mul_assoc, ← exp_add]
      congr 2
      ring
    refine ⟨fun i => ?_, fun hv s => ?_⟩
    · rw [hcost, exp_add]
      exact mul_le_mul_of_nonneg_right (H.bulk.single _) (exp_pos _).le
    · rw [Finset.sum_congr rfl fun i _ => hcost i, ← Finset.sum_mul, exp_add]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      have := H.bulk.range hv (s.map ⟨withY k, withY_injective k⟩)
      rwa [Finset.sum_map] at this

/-- The `n`-th coefficient of the expansion. -/
theorem quote_yExpand (H : Quote e v σ h m b M) (n : ℕ) :
    Quote (fun j => e (some j)) v σ (fun j => h (some j)) (fun j => m (some j))
      (b + h none / (e none : ℕ) * (n + m none)) ((M.map yExpand).map (PowerSeries.coeff n)) := by
  rw [map_yExpand_coeff]
  exact quote_ySlice H n

/-- The first `D` coefficients of the expansion, with one offset: the input format of
`ScalarGates.quote_taylorGate`. -/
theorem quote_yExpand_lt (H : Quote e v σ h m b M) (hh : 0 ≤ h none) {D n : ℕ} (hn : n < D) :
    Quote (fun j => e (some j)) v σ (fun j => h (some j)) (fun j => m (some j))
      (b + h none / (e none : ℕ) * (D + m none)) ((M.map yExpand).map (PowerSeries.coeff n)) := by
  refine (quote_yExpand H n).mono_b ?_
  have : (n : ℝ) ≤ D := by exact_mod_cast hn.le
  have hd : 0 ≤ h none / (e none : ℕ) := div_nonneg hh (Nat.cast_nonneg _)
  nlinarith

end

end SectionConjecture.LogBound.ArcGates
