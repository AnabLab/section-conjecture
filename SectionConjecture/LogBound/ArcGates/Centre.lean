import SectionConjecture.LogBound.ArcGates.Expand
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename

/-!
# The moving root at a centre

At a centre `α` of the moving coordinate the arc gates use `w₀ = α(1 + y)` with the relative
displacement `y` ([S] eq:energy-gate, `pocode.tex` §18.6). With a unit `c` such that `c^N = α`
(`2^{1/N}`, `wMidRoot` or `1`), the moving root is `w₀^{1/N} = c · (1+y)^{1/N}`
(`zAt N c`), a unit of `Puiseux (Option L) K` with `y = none`.

* `lift`: series in `L` as series without `y` (openai/math's `Puiseux.rename`), with
  `yExpand (lift F) = C F`.
* `agroundRing`: the series with nonnegative exponents form a subring. They have no negative
  powers of `y`, so `yExpand` is multiplicative on them.
* `yVar`, `yRoot N = (1+y)^{1/N}` (openai/math's `Puiseux.radical`) and `zAt N c`, with
  `zAt_pow : z^N = α (1 + y)`.
* Costs: `bill_yRoot` (offset `𝟙_{v|∞}/N` once the slope at `y` is at least `10 · wild v N`),
  `bill_lift`, `bill_zAt_pow`, `bill_zAt_inv_pow`, `bill_constUnit`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real HahnSeries

variable {L K : Type} [Field K]

/-! ### Series without `y` -/

/-- The variables of `L` among those of `Option L`. -/
def someEmb (L : Type) : L ↪ Option L := ⟨some, Option.some_injective L⟩

theorem pad_someEmb (a : L → ℤ) : pad (someEmb L) a = withY 0 a := by
  funext o
  cases o with
  | none => exact pad_off _ _ (by rintro ⟨j, hj⟩; cases hj)
  | some j => exact pad_apply (someEmb L) a j

/-- A series in `L`, as a series in `Option L` without `y`. -/
def lift : Puiseux L K →+* Puiseux (Option L) K := Puiseux.rename (someEmb L)

theorem ySlice_lift (F : Puiseux L K) (k : ℤ) :
    ySlice k (lift F) = if k = 0 then F else 0 := by
  ext i
  rw [ySlice_coeff]
  split_ifs with hk
  · subst hk
    rw [← pad_someEmb, lift, coeff_rename]
  · rw [HahnSeries.coeff_zero, lift, coeff_rename_off]
    rintro ⟨a, ha⟩
    rw [pad_someEmb] at ha
    exact hk (congrFun ha none).symm

theorem yExpand_lift (F : Puiseux L K) : yExpand (lift F) = PowerSeries.C F := by
  ext n : 1
  rw [coeff_yExpand, ySlice_lift, PowerSeries.coeff_C]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn]

theorem lift_C (x : K) : lift (C x : Puiseux L K) = C x := rename_C _ x

/-- The series with nonnegative exponents. -/
def agroundRing (J : Type) (K : Type) [Field K] : Subring (Puiseux J K) where
  carrier := {F | Aground F}
  mul_mem' hF hG := Aground.mul hF hG
  one_mem' := aground_one
  add_mem' hF hG := Aground.add hF hG
  zero_mem' := aground_zero
  neg_mem' hF := Aground.neg hF

theorem mem_agroundRing {J : Type} {F : Puiseux J K} : F ∈ agroundRing J K ↔ Aground F :=
  Iff.rfl

theorem C_mem_agroundRing {J : Type} (x : K) : (C x : Puiseux J K) ∈ agroundRing J K :=
  aground_C x

theorem algebraMap_mem_agroundRing {J : Type} (x : K) :
    algebraMap K (Puiseux J K) x ∈ agroundRing J K :=
  aground_C x

theorem lift_mem_agroundRing {F : Puiseux L K} (hF : Aground F) :
    lift F ∈ agroundRing (Option L) K := by
  intro i hi
  rw [lift, support_rename] at hi
  obtain ⟨a, ha, rfl⟩ := hi
  exact (pad_nonneg _ a).mpr (hF a ha)

theorem yNonneg_of_mem {F : Puiseux (Option L) K} (hF : F ∈ agroundRing (Option L) K) :
    YNonneg F :=
  yNonneg_of_aground hF

/-- A nonzero constant as a unit. -/
def constUnit {J : Type} (x : K) (hx : x ≠ 0) : (Puiseux J K)ˣ :=
  Units.map (C : K →+* Puiseux J K).toMonoidHom (Units.mk0 x hx)

theorem constUnit_val {J : Type} (x : K) (hx : x ≠ 0) :
    (constUnit (J := J) x hx : Puiseux J K) = C x := rfl

theorem constUnit_inv_val {J : Type} (x : K) (hx : x ≠ 0) :
    (↑(constUnit (J := J) x hx)⁻¹ : Puiseux J K) = C x⁻¹ := by
  rw [constUnit, ← map_inv, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  rfl

theorem aground_constUnit {J : Type} (x : K) (hx : x ≠ 0) :
    Aground (constUnit (J := J) x hx : Puiseux J K) := aground_C x

theorem aground_constUnit_inv {J : Type} (x : K) (hx : x ≠ 0) :
    Aground (↑(constUnit (J := J) x hx)⁻¹ : Puiseux J K) := by
  rw [constUnit_inv_val]
  exact aground_C _

theorem bill_constUnit {J : Type} [Fintype J] {v : Option Nat.Primes} {σ : K →+* completedAt v} {e' : J → ℕ+} {h' : J → ℝ} (x : K)
    (hx : x ≠ 0) :
    Bill e' v σ h' 0 (log ‖σ x‖) ((constUnit (J := J) x hx : (Puiseux J K)ˣ) : Puiseux J K) ∧
      Bill e' v σ h' 0 (log ‖σ x⁻¹‖) (↑(constUnit (J := J) x hx)⁻¹ : Puiseux J K) := by
  have h0 : ∀ z : K, z ≠ 0 → ‖σ z‖ ≤ exp (log ‖σ z‖) := fun z hz =>
    (exp_log (norm_pos_iff.mpr ((map_ne_zero σ).mpr hz))).ge
  refine ⟨?_, ?_⟩
  · rw [constUnit_val]
    exact bill_C (h0 x hx)
  · rw [constUnit_inv_val]
    exact bill_C (h0 _ (inv_ne_zero hx))

/-! ### The displacement and the moving root -/

/-- The displacement `y`. -/
def yVar : Puiseux (Option L) K := single (withY 1 0) 1

theorem withY_one_pos : 0 < withY 1 (0 : L → ℤ) := by
  refine lt_of_le_of_ne (fun o => ?_) (fun h => ?_)
  · cases o <;> simp [withY]
  · have := congrFun h none
    simp at this

theorem based_yVar : Based (yVar : Puiseux (Option L) K) :=
  based_single withY_one_pos

variable [CharZero K] [Fintype L]

/-- `(1 + y)^{1/N}`. -/
def yRoot (N : ℕ) : (Puiseux (Option L) K)ˣ := radical N yVar

theorem yRoot_pow (N : ℕ) [NeZero N] :
    ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) ^ N = 1 + yVar :=
  radical_pow based_yVar

theorem yRoot_zpow_mem (N : ℕ) (j : ℤ) :
    ((yRoot N ^ j : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) ∈
      agroundRing (Option L) K :=
  radical_aground N _ j

/-- The moving root `w₀^{1/N}` at `w₀ = α(1+y)`, for a unit `c` with `c^N = α`. -/
def zAt (N : ℕ) (c : (Puiseux L K)ˣ) : (Puiseux (Option L) K)ˣ :=
  Units.map lift.toMonoidHom c * yRoot N

theorem zAt_val (N : ℕ) (c : (Puiseux L K)ˣ) :
    (zAt N c : Puiseux (Option L) K) = lift (c : Puiseux L K) * ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) :=
  rfl

theorem zAt_inv_val (N : ℕ) (c : (Puiseux L K)ˣ) :
    (↑(zAt N c)⁻¹ : Puiseux (Option L) K) = lift ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K) *
      (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) := by
  rw [zAt, mul_inv, Units.val_mul, ← map_inv]
  rfl

theorem zAt_pow (N : ℕ) [NeZero N] (c : (Puiseux L K)ˣ) :
    (zAt N c : Puiseux (Option L) K) ^ N =
      lift ((c : Puiseux L K) ^ N) * (1 + yVar) := by
  rw [zAt_val, mul_pow, yRoot_pow, map_pow]

theorem zAt_pow_mem (N : ℕ) {c : (Puiseux L K)ˣ} (hc : Aground (c : Puiseux L K)) (n : ℕ) :
    (zAt N c : Puiseux (Option L) K) ^ n ∈ agroundRing (Option L) K := by
  refine Subring.pow_mem _ ?_ n
  rw [zAt_val]
  exact Subring.mul_mem _ (lift_mem_agroundRing hc) (by simpa using yRoot_zpow_mem N 1)

theorem zAt_inv_pow_mem (N : ℕ) {c : (Puiseux L K)ˣ}
    (hc : Aground ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (n : ℕ) :
    (↑(zAt N c)⁻¹ : Puiseux (Option L) K) ^ n ∈ agroundRing (Option L) K := by
  refine Subring.pow_mem _ ?_ n
  rw [zAt_inv_val]
  exact Subring.mul_mem _ (lift_mem_agroundRing hc) (by simpa using yRoot_zpow_mem N (-1))

/-! ### Costs -/

variable {e : Option L → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
  {h : Option L → ℝ}

omit [CharZero K] in
theorem bill_yVar {N : ℕ} (hy : 10 * wild v N ≤ h none / (e none : ℕ)) :
    Bill e v σ h 0 (-10 * wild v N) (yVar : Puiseux (Option L) K) := by
  refine bill_single (by simpa using withY_one_pos.le) ?_
  have hd : depth e h (withY 1 0 + 0) = h none / (e none : ℕ) := by
    simp [depth, Fintype.sum_option]
  rw [map_one, norm_one, hd]
  exact one_le_exp (by linarith)

theorem bill_yRoot {N : ℕ} [NeZero N] (hy : 10 * wild v N ≤ h none / (e none : ℕ)) :
    Bill e v σ h 0 (infinity v / N) ((yRoot N : (Puiseux (Option L) K)ˣ) : Puiseux (Option L) K) :=
  (bill_yVar hy).radical based_yVar

theorem bill_yRoot_inv {N : ℕ} [NeZero N] (hy : 10 * wild v N ≤ h none / (e none : ℕ)) :
    Bill e v σ h 0 (infinity v / N) (↑(yRoot (L := L) (K := K) N)⁻¹ : Puiseux (Option L) K) :=
  (bill_yVar hy).radical_inv based_yVar

omit [CharZero K] in
theorem bill_lift {m : L → ℤ} {b : ℝ} {F : Puiseux L K}
    (H : Bill (fun j => e (some j)) v σ (fun j => h (some j)) m b F) :
    Bill e v σ h (withY 0 m) b (lift F) := by
  have hbox : (box F).map (rename (someEmb L)) = box (lift F) := by
    ext
    rfl
  have hp := H.pole.rename (someEmb L)
  have hb := H.bulk.rename (someEmb L) (e := e) (h := h)
  rw [pad_someEmb, hbox] at hp hb
  exact ⟨hp, hb⟩

/-- The powers of the moving root. -/
theorem bill_zAt_pow {N : ℕ} [NeZero N] (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    {c : (Puiseux L K)ˣ} {b : ℝ}
    (hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 b (c : Puiseux L K)) (n : ℕ) :
    Bill e v σ h 0 (n * (b + infinity v / N)) ((zAt N c : Puiseux (Option L) K) ^ n) := by
  have H := ((bill_lift hc).mul (bill_yRoot hy)).pow n
  rw [withY_zero, zero_add, smul_zero] at H
  rwa [zAt_val]

theorem bill_zAt_inv_pow {N : ℕ} [NeZero N] (hy : 10 * wild v N ≤ h none / (e none : ℕ))
    {c : (Puiseux L K)ˣ} {b : ℝ}
    (hc : Bill (fun j => e (some j)) v σ (fun j => h (some j)) 0 b
      ((c⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) (n : ℕ) :
    Bill e v σ h 0 (n * (b + infinity v / N))
      ((↑(zAt N c)⁻¹ : Puiseux (Option L) K) ^ n) := by
  have H := ((bill_lift hc).mul (bill_yRoot_inv hy)).pow n
  rw [withY_zero, zero_add, smul_zero] at H
  rwa [zAt_inv_val]

end

end SectionConjecture.LogBound.ArcGates
