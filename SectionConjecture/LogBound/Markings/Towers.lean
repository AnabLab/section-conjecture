import SectionConjecture.LogBound.Markings.Offsets
import SectionConjecture.LogBound.Scales.Stages

/-!
# Size of the alternative marking list and of the full record space

For the choices in (12.2) we have ε = λ₀. In particular both short
and long divisions use the same dyadic power before the Kummer loss.
The long quotient has exponent arbitrarily close to λ₀. The cost for
one record uses the full level raised to the rank, only once.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)

/-- Divisibility condition in §12 before Proposition 12.1. -/
def feasible (i : ℕ) : Prop := 2 ^ f.s (r.round.index i) ∣ (2 ^ r.level i : ℕ)

theorem feasible_eventually : ∀ᶠ i in atTop, r.feasible i := r.divides

/-- The actual levels of (12.2), indexed by the same sequence. -/
def tower (i : ℕ) (hi : r.feasible i) : Tower where
  N := 2 ^ r.level i
  M := 2 ^ f.s (r.round.index i)
  D := 2 ^ r.level i / 2 ^ f.s (r.round.index i)
  T := 2 ^ r.level i
  short := by positivity
  index := by positivity
  long := Nat.div_pos (Nat.le_of_dvd (by positivity) hi) (by positivity)
  factors := (Nat.mul_div_cancel' hi).symm

theorem binary (i : ℕ) (hi : 1 ≤ r.round.k i) :
    (2 : ℝ) ^ r.level i ≤ (r.round.k i : ℝ) ^ r.window.lambda₀ ∧
    (r.round.k i : ℝ) ^ r.window.lambda₀ ≤ (2 : ℝ) ^ r.level i * 2 := by
  have hx : (1 : ℝ) ≤ r.round.k i := by exact_mod_cast hi
  have h₂ : (1 : ℝ) < 2 := by norm_num
  let u := r.window.lambda₀ * Real.logb 2 (r.round.k i)
  have hu : 0 ≤ u := mul_nonneg r.window.positive.le (Real.logb_nonneg h₂ hx)
  have he : (r.round.k i : ℝ) ^ r.window.lambda₀ = (2 : ℝ) ^ u := by
    rw [show u = Real.logb 2 (r.round.k i) * r.window.lambda₀ by exact mul_comm _ _,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) h₂.ne' (zero_lt_one.trans_le hx)]
  rw [he, ← Real.rpow_natCast, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  exact ⟨Real.rpow_le_rpow_of_exponent_le h₂.le (Nat.floor_le hu),
    Real.rpow_le_rpow_of_exponent_le h₂.le (Nat.lt_floor_add_one u).le⟩

/-- The loss in the full fiber of Proposition 12.1(1) is subpower. -/
theorem quotient (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ hi : r.feasible i,
    (r.round.k i : ℝ) ^ (r.window.lambda₀ - ε) ≤ (r.tower i hi).D := by
  have ht : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [r.round.increasing.tendsto_atTop.eventually_ge_atTop 1, r.index _ (half_pos hε),
    ((tendsto_rpow_atTop (half_pos hε)).comp ht).eventually_ge_atTop 2] with i hk hm h₂
  intro hi
  let t := r.tower i hi
  have hx : (0 : ℝ) < r.round.k i := by exact_mod_cast (show 0 < r.round.k i by omega)
  have h : (t.M : ℝ) * 2 ≤ (r.round.k i : ℝ) ^ ε := by
    have h₁ : (t.M : ℝ) ≤ (r.round.k i : ℝ) ^ (ε / 2) := by
      change ((2 ^ f.s (r.round.index i) : ℕ) : ℝ) ≤ _
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm
    calc
      _ ≤ (r.round.k i : ℝ) ^ (ε / 2) * (r.round.k i : ℝ) ^ (ε / 2) :=
        mul_le_mul h₁ h₂ (by norm_num) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx, add_halves]
  rw [Real.rpow_sub hx, div_le_iff₀ (by positivity)]
  apply le_trans (r.binary i hk).2
  have ht' : (2 : ℝ) ^ r.level i = (t.T : ℝ) := by simp [t, tower]
  rw [ht', t.factors, Nat.cast_mul, mul_comm (t.M : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The exponent in (12.3) (`eq:dens5`), before the subpower loss for
the ground field and the degree of the unmarked cover. -/
theorem records (i : ℕ) (hi : r.feasible i) (hk : 1 ≤ r.round.k i) :
    (Nat.card (Records (2 * f.π.a) (r.tower i hi).n) : ℝ) ≤
      (r.round.k i : ℝ) ^ (((2 * f.π.a : ℕ) : ℝ) * (r.window.lambda₀ + r.window.lambda₀)) := by
  have ht : (r.tower i hi).n = 2 ^ r.level i * 2 ^ r.level i := rfl
  have hx : (0 : ℝ) < r.round.k i := by exact_mod_cast (show 0 < r.round.k i by omega)
  rw [Records, Nat.card_fun, Nat.card_fin, Nat.card_zmod, ht, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, mul_comm ((2 * f.π.a : ℕ) : ℝ), Real.rpow_mul_natCast hx.le,
    Real.rpow_add hx]
  have h := (r.binary i hk).1
  exact pow_le_pow_left₀ (by positivity) (mul_self_le_mul_self (by positivity) h) _

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
