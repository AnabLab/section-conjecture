import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# S8a. The parameters of Masser's §4 and the final inequality

With one copy of the variables (`t = 1`) we take, for a degree bound `D`,
`L' = D⁶` (the degree of the auxiliary polynomial in each variable), `S₀ = D¹⁰` (the
number of zeros imposed by Siegel's lemma) and `S = K₇ (g + 2)^(g+1) D^(6(g+1))` (the
number of zeros required by the special zero estimate). The extrapolation radius is
`R = c² S² D`. All the other quantities of the proof (the height of the points, the size
`X` of the coefficients, the Liouville bound) are then `O(D⁹)`, so the inequality that
gives the contradiction in Masser's Lemma 15, `(… = O(D⁹)) < S₀ = D¹⁰`, holds for large `D`.
-/

open Real

namespace SectionConjecture.Masser.S8a.Num

noncomputable section

/-- The constants of the proof. -/
structure Consts where
  g : ℕ
  d₀ : ℕ
  K₇ : ℕ
  N : ℕ
  c : ℝ
  CS : ℝ
  h₁ : ℝ
  cθ : ℝ
  cb : ℝ
  A : ℝ
  c₀ : ℝ

namespace Consts

variable (k : Consts)

/-- Admissible constants. -/
structure Ok : Prop where
  g : 1 ≤ k.g
  d₀ : 1 ≤ k.d₀
  K₇ : 1 ≤ k.K₇
  N : 1 ≤ k.N
  c : 2 ≤ k.c
  CS : 0 < k.CS
  h₁ : 0 ≤ k.h₁
  cθ : 0 ≤ k.cθ
  A : 1 ≤ k.A
  c₀ : 0 ≤ k.c₀

/-- The degree `L' = D⁶` of the auxiliary polynomial in each variable. -/
def Lp (D : ℕ) : ℕ := D ^ 6

/-- The number `S₀ = D¹⁰` of zeros imposed by Siegel's lemma. -/
def S₀ (D : ℕ) : ℕ := D ^ 10

/-- The number `S = K₇ (g + 2)^(g+1) D^(6(g+1))` of zeros required by the zero estimate. -/
def Sn (D : ℕ) : ℕ := k.K₇ * (k.g + 2) ^ (k.g + 1) * D ^ (6 * (k.g + 1))

/-- The extrapolation radius `R = c² S² D`. -/
def R (D : ℕ) : ℝ := k.c ^ 2 * (k.Sn D : ℝ) ^ 2 * D

/-- The bound `log S + 2 g h₁` for the height of the points. -/
def Hy (D : ℕ) : ℝ := log (k.Sn D) + 2 * k.g * k.h₁

/-- The bound for the logarithm of the coefficients of the auxiliary polynomial. -/
def X (D : ℕ) : ℝ :=
  k.CS * (log ((Lp D + 1) ^ (k.g + 1) : ℕ) + (k.d₀ * D : ℕ) * ((k.g + 1) * Lp D * k.Hy D) + 1)

/-- The height cost of the coordinates of the points. -/
def rW (D : ℕ) : ℝ := 3 + (k.d₀ * D : ℕ) + (k.h₁ + k.N * k.c₀)

/-- The height cost of the auxiliary points `(φ(s), ψ(s))`. -/
def cL (D : ℕ) : ℝ := 3 + (k.d₀ * D : ℕ) + k.Hy D

/-- The bound `exp (cθ (1 + cb²))` for the theta functions on the disc. -/
def Gθ : ℝ := exp (k.cθ * (1 + k.cb ^ 2))

/-- The bound `N A Gθ` for the linear forms in the theta functions on the disc. -/
def G : ℝ := k.N * k.A * k.Gθ

/-- The left side of the final inequality. -/
def lhs (D : ℕ) : ℝ :=
  ((Lp D : ℝ) + 1) * log (k.R D) + log ((Lp D + 1) ^ (k.g + 1) : ℕ) + k.X D +
    k.g * Lp D * log k.G + k.g * Lp D * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2) +
    k.cL D * ((k.g + 1) * (k.g + 1) * Lp D + k.X D + (k.g + 1) * Lp D * k.cL D)

variable {k}

theorem one_le_Gθ (hk : k.Ok) : 1 ≤ k.Gθ :=
  one_le_exp (mul_nonneg hk.cθ (by positivity))

theorem one_le_G (hk : k.Ok) : 1 ≤ k.G := by
  have hN : (1 : ℝ) ≤ k.N := by exact_mod_cast hk.N
  have h := mul_le_mul hN hk.A zero_le_one (by linarith)
  have := mul_le_mul h (one_le_Gθ hk) zero_le_one (by nlinarith)
  simpa [G] using this

theorem one_le_Sn (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ k.Sn D := by
  unfold Sn
  have h1 : 1 ≤ (k.g + 2) ^ (k.g + 1) := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ D ^ (6 * (k.g + 1)) := Nat.one_le_pow _ _ hD
  have := Nat.mul_le_mul (Nat.mul_le_mul hk.K₇ h1) h2
  simpa using this

theorem S₀_le_Sn (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : S₀ D ≤ k.Sn D := by
  unfold S₀ Sn
  have h1 : D ^ 10 ≤ D ^ (6 * (k.g + 1)) :=
    Nat.pow_le_pow_right hD (by have := hk.g; omega)
  have h2 : 0 < k.K₇ * (k.g + 2) ^ (k.g + 1) :=
    Nat.mul_pos hk.K₇ (Nat.pow_pos (by omega))
  exact h1.trans (Nat.le_mul_of_pos_left _ h2)

/-- `log x ≤ x`. -/
theorem log_le_self' {x : ℝ} (hx : 0 ≤ x) : log x ≤ x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, log_zero]
  · exact (log_le_sub_one_of_pos h).trans (by linarith)

variable (k) in
/-- `α = K₇ (g + 2)^(g+1)`, so that `S = α D^(6(g+1))`. -/
def α : ℕ := k.K₇ * (k.g + 2) ^ (k.g + 1)

theorem one_le_α (hk : k.Ok) : 1 ≤ k.α :=
  Nat.mul_le_mul hk.K₇ (Nat.one_le_pow _ _ (by omega)) |>.trans_eq' (by ring)

theorem Sn_eq (D : ℕ) : (k.Sn D : ℝ) = k.α * (D : ℝ) ^ (6 * (k.g + 1)) := by
  unfold Sn α
  push_cast
  ring

theorem Lp_cast (D : ℕ) : (Lp D : ℝ) = (D : ℝ) ^ 6 := by simp [Lp]

theorem log_α_nonneg : 0 ≤ log (k.α : ℝ) := log_natCast_nonneg _

theorem log_Sn_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) :
    log (k.Sn D : ℝ) ≤ log (k.α : ℝ) + 6 * (k.g + 1) * D := by
  have hα : (0 : ℝ) < k.α := by exact_mod_cast one_le_α hk
  have hx : (0 : ℝ) < D := by exact_mod_cast hD
  rw [Sn_eq, log_mul hα.ne' (by positivity), log_pow]
  have := log_le_self' hx.le
  have h6 : (0 : ℝ) ≤ ((6 * (k.g + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left this h6
  push_cast at this ⊢
  linarith

variable (k) in
/-- The constant `b₁` with `Hy D ≤ b₁ D`. -/
def b₁ : ℝ := log (k.α : ℝ) + 6 * (k.g + 1) + 2 * k.g * k.h₁

theorem b₁_nonneg (hk : k.Ok) : 0 ≤ k.b₁ := by
  unfold b₁
  have := log_α_nonneg (k := k)
  have := hk.h₁
  positivity

theorem Hy_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.Hy D ≤ k.b₁ * D := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 := log_Sn_le hk hD
  have h2 : log (k.α : ℝ) ≤ log (k.α : ℝ) * D := le_mul_of_one_le_right log_α_nonneg hx
  have h3 : 2 * k.g * k.h₁ ≤ 2 * k.g * k.h₁ * D :=
    le_mul_of_one_le_right (by have := hk.h₁; positivity) hx
  unfold Hy b₁
  linarith

theorem Hy_nonneg (hk : k.Ok) (D : ℕ) : 0 ≤ k.Hy D := by
  unfold Hy
  have := log_natCast_nonneg (k.Sn D)
  have := hk.h₁
  positivity

theorem logJ_le {D : ℕ} (hD : 1 ≤ D) :
    log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) ≤ 7 * (k.g + 1) * D := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  push_cast
  rw [log_pow, Lp_cast]
  have h6 : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ hx
  have h2 : (D : ℝ) ^ 6 + 1 ≤ 2 * (D : ℝ) ^ 6 := by linarith
  have h3 : log ((D : ℝ) ^ 6 + 1) ≤ log 2 + 6 * log D := by
    calc log ((D : ℝ) ^ 6 + 1) ≤ log (2 * (D : ℝ) ^ 6) := log_le_log (by positivity) h2
      _ = log 2 + 6 * log D := by
        rw [log_mul (by norm_num) (by positivity), log_pow]; push_cast; ring
  have h4 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 := log_le_self' (show (0 : ℝ) ≤ D by linarith)
  have h7 : log ((D : ℝ) ^ 6 + 1) ≤ 7 * D := by linarith
  have := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ (k.g : ℝ) + 1 by positivity)
  push_cast
  linarith

variable (k) in
/-- The constant `b₂` with `X D ≤ b₂ D⁸`. -/
def b₂ : ℝ := k.CS * (7 * (k.g + 1) + k.d₀ * (k.g + 1) * k.b₁ + 1)

theorem X_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.X D ≤ k.b₂ * (D : ℝ) ^ 8 := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hp1 : (D : ℝ) ≤ (D : ℝ) ^ 8 := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ 8 by norm_num)
  have hp8 : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hx
  have e1 : log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) ≤ 7 * (k.g + 1) * (D : ℝ) ^ 8 :=
    (logJ_le hD).trans (mul_le_mul_of_nonneg_left hp1 (by positivity))
  have e2 : ((k.d₀ * D : ℕ) : ℝ) * ((k.g + 1) * Lp D * k.Hy D) ≤
      k.d₀ * (k.g + 1) * k.b₁ * (D : ℝ) ^ 8 := by
    rw [Lp_cast]
    push_cast
    have := Hy_le hk hD
    calc (k.d₀ : ℝ) * D * ((k.g + 1) * (D : ℝ) ^ 6 * k.Hy D)
        = k.d₀ * (k.g + 1) * (D : ℝ) ^ 7 * k.Hy D := by ring
      _ ≤ k.d₀ * (k.g + 1) * (D : ℝ) ^ 7 * (k.b₁ * D) := by gcongr
      _ = k.d₀ * (k.g + 1) * k.b₁ * (D : ℝ) ^ 8 := by ring
  unfold X b₂
  have hCS := hk.CS
  calc k.CS * (log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) + ((k.d₀ * D : ℕ) : ℝ) *
        ((k.g + 1) * Lp D * k.Hy D) + 1)
      ≤ k.CS * (7 * (k.g + 1) * (D : ℝ) ^ 8 + k.d₀ * (k.g + 1) * k.b₁ * (D : ℝ) ^ 8 +
        (D : ℝ) ^ 8) := by gcongr
    _ = k.CS * (7 * (k.g + 1) + k.d₀ * (k.g + 1) * k.b₁ + 1) * (D : ℝ) ^ 8 := by ring

theorem X_nonneg (hk : k.Ok) (D : ℕ) : 0 ≤ k.X D := by
  unfold X
  have := hk.CS
  have := Hy_nonneg hk D
  have := log_natCast_nonneg ((Lp D + 1) ^ (k.g + 1))
  positivity

theorem b₂_nonneg (hk : k.Ok) : 0 ≤ k.b₂ := by
  unfold b₂
  have := hk.CS
  have := b₁_nonneg hk
  positivity

theorem one_le_R (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ k.R D := by
  unfold R
  have hS : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h1 : (1 : ℝ) ≤ k.c ^ 2 := by nlinarith [hk.c]
  have h2 : (1 : ℝ) ≤ (k.Sn D : ℝ) ^ 2 := one_le_pow₀ hS
  have := mul_le_mul h1 h2 zero_le_one (by positivity)
  have := mul_le_mul this hx zero_le_one (by positivity)
  simpa using this

variable (k) in
/-- The constant `b₃` with `log (R D) ≤ b₃ D`. -/
def b₃ : ℝ := 2 * log k.c + 2 * (log (k.α : ℝ) + 6 * (k.g + 1)) + 1

theorem logR_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : log (k.R D) ≤ k.b₃ * D := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hS : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD
  have hc : 0 < k.c := by linarith [hk.c]
  have hlogc : 0 ≤ log k.c := log_nonneg (by linarith [hk.c])
  have h1 := log_Sn_le hk hD
  have h2 : 2 * log k.c ≤ 2 * log k.c * D := le_mul_of_one_le_right (by positivity) hx
  have h3 : 2 * log (k.α : ℝ) ≤ 2 * log (k.α : ℝ) * D :=
    le_mul_of_one_le_right (by have := log_α_nonneg (k := k); positivity) hx
  have h4 := log_le_self' (show (0 : ℝ) ≤ D by linarith)
  unfold R b₃
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow]
  push_cast
  linarith

theorem logR_nonneg (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : 0 ≤ log (k.R D) :=
  log_nonneg (one_le_R hk hD)

variable (k) in
/-- The constant `b₄` with `rW D ≤ b₄ D`. -/
def b₄ : ℝ := 3 + k.d₀ + k.h₁ + k.N * k.c₀

theorem rW_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.rW D ≤ k.b₄ * D := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have := hk.h₁
  have := hk.c₀
  have h : 3 + k.h₁ + k.N * k.c₀ ≤ (3 + k.h₁ + k.N * k.c₀) * D :=
    le_mul_of_one_le_right (by positivity) hx
  unfold rW b₄
  push_cast
  linarith

theorem rW_nonneg (hk : k.Ok) (D : ℕ) : 0 ≤ k.rW D := by
  unfold rW
  have := hk.h₁
  have := hk.c₀
  positivity

variable (k) in
/-- The constant `b₅` with `cL D ≤ b₅ D`. -/
def b₅ : ℝ := 3 + k.d₀ + k.b₁

theorem cL_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.cL D ≤ k.b₅ * D := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have := Hy_le hk hD
  unfold cL b₅
  push_cast
  linarith

theorem cL_nonneg (hk : k.Ok) (D : ℕ) : 0 ≤ k.cL D := by
  unfold cL
  have := Hy_nonneg hk D
  positivity

variable (k) in
/-- An auxiliary constant of the bound `lhs D ≤ Kbig D⁹`. -/
def b₆ : ℝ := (k.g + 1) * (k.g + 1) + k.b₂ + (k.g + 1) * k.b₅

variable (k) in
/-- The constant `K` with `lhs D ≤ K D⁹`. -/
def Kbig : ℝ :=
  2 * k.b₃ + 7 * (k.g + 1) + k.b₂ + k.g * log k.G + k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * k.b₄ ^ 2) +
    k.b₅ * k.b₆

theorem lhs_le (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.lhs D ≤ k.Kbig * (D : ℝ) ^ 9 := by
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hp : ∀ a b : ℕ, a ≤ b → (D : ℝ) ^ a ≤ (D : ℝ) ^ b := fun a b h => pow_le_pow_right₀ hx h
  have hb₃ : 0 ≤ k.b₃ := by
    unfold b₃
    have := log_nonneg (show (1 : ℝ) ≤ k.c by linarith [hk.c])
    have := log_α_nonneg (k := k)
    positivity
  have hb₅ : 0 ≤ k.b₅ := by unfold b₅; have := b₁_nonneg hk; positivity
  have hcb : 0 ≤ k.cθ * (1 + k.cb ^ 2) := mul_nonneg hk.cθ (by positivity)
  have hlogG : 0 ≤ log k.G := log_nonneg (one_le_G hk)
  have hX0 := X_nonneg hk D
  have hcL0 := cL_nonneg hk D
  unfold lhs
  rw [Lp_cast]
  have t1 : ((D : ℝ) ^ 6 + 1) * log (k.R D) ≤ 2 * k.b₃ * (D : ℝ) ^ 9 := by
    have h6 : (D : ℝ) ^ 6 + 1 ≤ 2 * (D : ℝ) ^ 6 := by linarith [one_le_pow₀ (n := 6) hx]
    calc ((D : ℝ) ^ 6 + 1) * log (k.R D) ≤ (2 * (D : ℝ) ^ 6) * (k.b₃ * D) :=
          mul_le_mul h6 (logR_le hk hD) (logR_nonneg hk hD) (by positivity)
      _ = 2 * k.b₃ * (D : ℝ) ^ 7 := by ring
      _ ≤ 2 * k.b₃ * (D : ℝ) ^ 9 := by gcongr; norm_num
  have t2 : log (((Lp D + 1) ^ (k.g + 1) : ℕ) : ℝ) ≤ 7 * (k.g + 1) * (D : ℝ) ^ 9 :=
    (logJ_le hD).trans (mul_le_mul_of_nonneg_left (by simpa using hp 1 9 (by norm_num))
      (by positivity))
  have t3 : k.X D ≤ k.b₂ * (D : ℝ) ^ 9 :=
    (X_le hk hD).trans (mul_le_mul_of_nonneg_left (hp 8 9 (by norm_num)) (b₂_nonneg hk))
  have t4 : (k.g : ℝ) * (D : ℝ) ^ 6 * log k.G ≤ k.g * log k.G * (D : ℝ) ^ 9 := by
    calc (k.g : ℝ) * (D : ℝ) ^ 6 * log k.G = k.g * log k.G * (D : ℝ) ^ 6 := by ring
      _ ≤ k.g * log k.G * (D : ℝ) ^ 9 := by gcongr; norm_num
  have t5 : (k.g : ℝ) * (D : ℝ) ^ 6 * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2) ≤
      k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * k.b₄ ^ 2) * (D : ℝ) ^ 9 := by
    have hr2 : k.rW D ^ 2 ≤ k.b₄ ^ 2 * (D : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (rW_nonneg hk D) (rW_le hk hD) 2
    have hm : k.cθ * (1 + k.cb ^ 2) ≤ k.cθ * (1 + k.cb ^ 2) * (D : ℝ) ^ 2 :=
      le_mul_of_one_le_right hcb (one_le_pow₀ hx)
    calc (k.g : ℝ) * (D : ℝ) ^ 6 * (k.cθ * (1 + k.cb ^ 2) + 2 * k.rW D ^ 2)
        ≤ k.g * (D : ℝ) ^ 6 * (k.cθ * (1 + k.cb ^ 2) * (D : ℝ) ^ 2 +
          2 * (k.b₄ ^ 2 * (D : ℝ) ^ 2)) := by gcongr
      _ = k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * k.b₄ ^ 2) * (D : ℝ) ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  have t6 : k.cL D * ((k.g + 1) * (k.g + 1) * (D : ℝ) ^ 6 + k.X D +
      (k.g + 1) * (D : ℝ) ^ 6 * k.cL D) ≤ k.b₅ * k.b₆ * (D : ℝ) ^ 9 := by
    have e1 : ((k.g : ℝ) + 1) * (k.g + 1) * (D : ℝ) ^ 6 ≤ (k.g + 1) * (k.g + 1) * (D : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_left (hp 6 8 (by norm_num)) (by positivity)
    have e2 : ((k.g : ℝ) + 1) * (D : ℝ) ^ 6 * k.cL D ≤ (k.g + 1) * k.b₅ * (D : ℝ) ^ 8 := by
      calc ((k.g : ℝ) + 1) * (D : ℝ) ^ 6 * k.cL D ≤ (k.g + 1) * (D : ℝ) ^ 6 * (k.b₅ * D) := by
            gcongr; exact cL_le hk hD
        _ = (k.g + 1) * k.b₅ * (D : ℝ) ^ 7 := by ring
        _ ≤ _ := by gcongr; norm_num
    have hin : ((k.g : ℝ) + 1) * (k.g + 1) * (D : ℝ) ^ 6 + k.X D +
        (k.g + 1) * (D : ℝ) ^ 6 * k.cL D ≤ k.b₆ * (D : ℝ) ^ 8 := by
      have := X_le hk hD
      have e3 : k.b₆ * (D : ℝ) ^ 8 = (k.g + 1) * (k.g + 1) * (D : ℝ) ^ 8 + k.b₂ * (D : ℝ) ^ 8 +
          (k.g + 1) * k.b₅ * (D : ℝ) ^ 8 := by unfold b₆; ring
      linarith
    calc k.cL D * ((k.g + 1) * (k.g + 1) * (D : ℝ) ^ 6 + k.X D +
          (k.g + 1) * (D : ℝ) ^ 6 * k.cL D)
        ≤ (k.b₅ * D) * (k.b₆ * (D : ℝ) ^ 8) :=
          mul_le_mul (cL_le hk hD) hin (by positivity) (by positivity)
      _ = k.b₅ * k.b₆ * (D : ℝ) ^ 9 := by ring
  have e : k.Kbig * (D : ℝ) ^ 9 = 2 * k.b₃ * (D : ℝ) ^ 9 + 7 * (k.g + 1) * (D : ℝ) ^ 9 +
      k.b₂ * (D : ℝ) ^ 9 + k.g * log k.G * (D : ℝ) ^ 9 +
      k.g * (k.cθ * (1 + k.cb ^ 2) + 2 * k.b₄ ^ 2) * (D : ℝ) ^ 9 +
      k.b₅ * k.b₆ * (D : ℝ) ^ 9 := by unfold Kbig; ring
  rw [e]
  linarith

/-- The final inequality holds for large `D`. -/
theorem exists_D₀ (hk : k.Ok) : ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    k.lhs D < S₀ D ∧ 4 * k.d₀ ≤ D ∧ 3 ≤ D := by
  refine ⟨⌈k.Kbig⌉₊ + 4 * k.d₀ + 3, by omega, fun D hD => ⟨?_, by omega, by omega⟩⟩
  have hD1 : 1 ≤ D := by omega
  have hK : k.Kbig < D := by
    have h1 : k.Kbig ≤ ⌈k.Kbig⌉₊ := Nat.le_ceil _
    have h2 : (⌈k.Kbig⌉₊ : ℝ) + 1 ≤ D := by exact_mod_cast (by omega : ⌈k.Kbig⌉₊ + 1 ≤ D)
    linarith
  calc k.lhs D ≤ k.Kbig * (D : ℝ) ^ 9 := lhs_le hk hD1
    _ < (D : ℝ) * (D : ℝ) ^ 9 := mul_lt_mul_of_pos_right hK (by positivity)
    _ = (S₀ D : ℝ) := by simp [S₀]; ring

/-- The decay factor of the extrapolation, for `R = c² S² D`. -/
theorem decay_le (hk : k.Ok) {D : ℕ} (hD : 3 ≤ D) :
    (k.c * k.Sn D / k.R D) ^ (S₀ D + 1) * (k.c * k.Sn D / S₀ D) ^ S₀ D ≤
      exp (-(S₀ D : ℝ)) := by
  have hD1 : 1 ≤ D := by omega
  have hc : 2 ≤ k.c := hk.c
  have hS : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD1
  have hS₀ : (1 : ℝ) ≤ S₀ D := by exact_mod_cast Nat.one_le_pow _ _ hD1
  have hx : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hR : 0 < k.R D := by unfold R; positivity
  have hq : k.c * k.Sn D / k.R D ≤ 1 := by
    rw [div_le_one hR]
    unfold R
    have h1 : (1 : ℝ) ≤ k.c * k.Sn D * D := by
      have := mul_le_mul (show (1 : ℝ) ≤ k.c by linarith) hS zero_le_one (by linarith)
      have := mul_le_mul this (show (1 : ℝ) ≤ D by linarith) zero_le_one (by positivity)
      linarith
    have h2 : k.c * k.Sn D ≤ k.c * k.Sn D * (k.c * k.Sn D * D) :=
      le_mul_of_one_le_right (by positivity) h1
    calc k.c * k.Sn D ≤ k.c * k.Sn D * (k.c * k.Sn D * D) := h2
      _ = k.c ^ 2 * (k.Sn D : ℝ) ^ 2 * D := by ring
  have hq0 : 0 ≤ k.c * k.Sn D / k.R D := by positivity
  have e : k.c * k.Sn D / k.R D * (k.c * k.Sn D / S₀ D) = 1 / (D * S₀ D) := by
    unfold R
    field_simp
  have h3 : 1 / ((D : ℝ) * S₀ D) ≤ exp (-1) := by
    rw [exp_neg, one_div]
    have he : exp 1 ≤ 3 := Real.exp_one_lt_three.le
    gcongr
    nlinarith
  have h4 : (k.c * k.Sn D / k.R D) ^ (S₀ D + 1) ≤ (k.c * k.Sn D / k.R D) ^ S₀ D :=
    pow_le_pow_of_le_one hq0 hq (Nat.le_succ _)
  calc (k.c * k.Sn D / k.R D) ^ (S₀ D + 1) * (k.c * k.Sn D / S₀ D) ^ S₀ D
      ≤ (k.c * k.Sn D / k.R D) ^ S₀ D * (k.c * k.Sn D / S₀ D) ^ S₀ D :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (1 / ((D : ℝ) * S₀ D)) ^ S₀ D := by rw [← mul_pow, e]
    _ ≤ exp (-1) ^ S₀ D := pow_le_pow_left₀ (by positivity) h3 _
    _ = exp (-(S₀ D : ℝ)) := by rw [← exp_nat_mul]; ring_nf

/-- `B^(-1/(2g)) = R⁻¹` for `B = R^(2g)`. -/
theorem rpow_pow_neg {R : ℝ} (hR : 0 < R) {g : ℕ} (hg : 1 ≤ g) :
    (R ^ (2 * g)) ^ (-(1 / (2 * g : ℝ))) = R⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
  have hg0 : (g : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have e : ((2 * g : ℕ) : ℝ) * -(1 / (2 * g : ℝ)) = -1 := by
    push_cast
    field_simp
  rw [e, Real.rpow_neg_one]

theorem cS_le_R (hk : k.Ok) {D : ℕ} (hD : 1 ≤ D) : k.c * k.Sn D ≤ k.R D := by
  unfold R
  have hS : (1 : ℝ) ≤ k.Sn D := by exact_mod_cast one_le_Sn hk hD
  have hx : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hc := hk.c
  have h1 : (1 : ℝ) ≤ k.c * k.Sn D * D := by
    have := mul_le_mul (show (1 : ℝ) ≤ k.c by linarith) hS zero_le_one (by linarith)
    have := mul_le_mul this hx zero_le_one (by positivity)
    linarith
  calc k.c * k.Sn D ≤ k.c * k.Sn D * (k.c * k.Sn D * D) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = k.c ^ 2 * (k.Sn D : ℝ) ^ 2 * D := by ring

variable (k) in
/-- The exponent `κ` of the number of multiples used: `S R^(2g) ≤ Cbig D^κ`. -/
def κ : ℕ := 6 * (k.g + 1) + (2 * (6 * (k.g + 1)) + 1) * (2 * k.g)

variable (k) in
/-- The exponent `μ` of the bound `Cbig D^μ` for the order of the torsion point. -/
def μ : ℕ := 6 * (2 * k.g + 1) + (2 * (6 * (k.g + 1)) + 1) * (2 * k.g)

variable (k) in
/-- The constant `C` of the bounds `C D^κ` and `C D^μ`. -/
def Cbig : ℝ := k.α * (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) +
  k.K₇ * ((k.g : ℝ) + 2) ^ (2 * k.g + 1) * (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g)

theorem Cbig_pos (hk : k.Ok) : 0 < k.Cbig := by
  have hα : (1 : ℝ) ≤ k.α := by exact_mod_cast one_le_α hk
  have hc := hk.c
  have : 0 < k.c ^ 2 * (k.α : ℝ) ^ 2 := by positivity
  have : 0 < (k.α : ℝ) := by linarith
  unfold Cbig
  positivity

theorem R_pow_eq (D : ℕ) : k.R D ^ (2 * k.g) =
    (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) *
      (D : ℝ) ^ ((2 * (6 * (k.g + 1)) + 1) * (2 * k.g)) := by
  unfold R
  rw [Sn_eq, show k.c ^ 2 * ((k.α : ℝ) * (D : ℝ) ^ (6 * (k.g + 1))) ^ 2 * D =
    k.c ^ 2 * (k.α : ℝ) ^ 2 * (D : ℝ) ^ (2 * (6 * (k.g + 1)) + 1) by ring, mul_pow, ← pow_mul]

/-- The multiples used: `S R^(2g) ≤ C D^κ`. -/
theorem mult_le (D : ℕ) :
    (k.Sn D : ℝ) * k.R D ^ (2 * k.g) ≤ k.Cbig * (D : ℝ) ^ k.κ := by
  rw [Sn_eq, R_pow_eq]
  have e : (k.α : ℝ) * (D : ℝ) ^ (6 * (k.g + 1)) * ((k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) *
      (D : ℝ) ^ ((2 * (6 * (k.g + 1)) + 1) * (2 * k.g))) =
      k.α * (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) * (D : ℝ) ^ k.κ := by
    unfold κ
    rw [pow_add]
    ring
  rw [e]
  unfold Cbig
  have : 0 ≤ (k.K₇ : ℝ) * ((k.g : ℝ) + 2) ^ (2 * k.g + 1) *
      (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) * (D : ℝ) ^ k.κ := by positivity
  linarith

/-- The degree of the polynomial in the zero estimate. -/
theorem Dp_le (D : ℕ) (hD : 1 ≤ D) :
    (((k.g + 1) * Lp D + 1 : ℕ) : ℝ) ≤ ((k.g : ℝ) + 2) * (D : ℝ) ^ 6 := by
  have : (1 : ℝ) ≤ (D : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hD)
  push_cast
  rw [Lp_cast]
  nlinarith

theorem Sn_eq' (D : ℕ) :
    (k.K₇ : ℝ) * (((k.g : ℝ) + 2) * (D : ℝ) ^ 6) ^ (k.g + 1) = k.Sn D := by
  unfold Sn
  push_cast
  rw [mul_pow, ← pow_mul]
  ring

/-- The number of zeros needed by the zero estimate is at most `S`. -/
theorem zeros_le {C₇ : ℝ} (hC₇ : C₇ ≤ k.K₇) {D : ℕ}
    (hD : 1 ≤ D) {s : ℕ}
    (hs : (s : ℝ) ≤ C₇ * (((k.g + 1) * Lp D + 1 : ℕ) : ℝ) ^ (k.g + 1)) :
    s ≤ k.Sn D := by
  have h1 := pow_le_pow_left₀ (by positivity) (Dp_le (k := k) D hD) (k.g + 1)
  have h2 : (s : ℝ) ≤ k.K₇ * (((k.g : ℝ) + 2) * (D : ℝ) ^ 6) ^ (k.g + 1) :=
    hs.trans (mul_le_mul hC₇ h1 (by positivity) (by positivity))
  rw [Sn_eq'] at h2
  exact_mod_cast h2

/-- The order of the torsion point: `s₀ b ≤ C D^μ`. -/
theorem order_le {C₇ : ℝ} (hC₇ : C₇ ≤ k.K₇) {D : ℕ}
    (hD : 1 ≤ D) {s₀ b : ℕ}
    (hs : (s₀ : ℝ) ≤ C₇ * (((k.g + 1) * Lp D + 1 : ℕ) : ℝ) ^ (2 * k.g + 1))
    (hb : (b : ℝ) ≤ k.R D ^ (2 * k.g)) : ((s₀ * b : ℕ) : ℝ) ≤ k.Cbig * (D : ℝ) ^ k.μ := by
  have h1 := pow_le_pow_left₀ (by positivity) (Dp_le (k := k) D hD) (2 * k.g + 1)
  have h2 : (s₀ : ℝ) ≤ k.K₇ * (((k.g : ℝ) + 2) * (D : ℝ) ^ 6) ^ (2 * k.g + 1) :=
    hs.trans (mul_le_mul hC₇ h1 (by positivity) (by positivity))
  have h3 : ((s₀ * b : ℕ) : ℝ) ≤ k.K₇ * (((k.g : ℝ) + 2) * (D : ℝ) ^ 6) ^ (2 * k.g + 1) *
      k.R D ^ (2 * k.g) := by
    push_cast
    exact mul_le_mul h2 hb (by positivity) (by positivity)
  refine h3.trans ?_
  rw [R_pow_eq, mul_pow, ← pow_mul]
  have e : (k.K₇ : ℝ) * (((k.g : ℝ) + 2) ^ (2 * k.g + 1) * (D : ℝ) ^ (6 * (2 * k.g + 1))) *
      ((k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) *
        (D : ℝ) ^ ((2 * (6 * (k.g + 1)) + 1) * (2 * k.g))) =
      k.K₇ * ((k.g : ℝ) + 2) ^ (2 * k.g + 1) * (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) *
        (D : ℝ) ^ k.μ := by
    unfold μ
    rw [pow_add]
    ring
  rw [e]
  unfold Cbig
  have hα : (0 : ℝ) ≤ k.α := Nat.cast_nonneg _
  have : 0 ≤ (k.α : ℝ) * (k.c ^ 2 * (k.α : ℝ) ^ 2) ^ (2 * k.g) * (D : ℝ) ^ k.μ := by
    positivity
  linarith

end Consts

end

end SectionConjecture.Masser.S8a.Num
