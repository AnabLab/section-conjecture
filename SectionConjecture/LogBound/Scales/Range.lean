import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Exponents for the simultaneous comparison

The range of `s` in (12.2) differs from that in S. Addendum Proposition 2
separates the common inequalities (R1)–(R6) from the additional margins
(R7)–(R9). The latter control the two errors in §23.5. We retain the bounds
for *all* choices in the intervals, since the rational choices can move
with the scale.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Scales

noncomputable section

/-- Parameters needed from (12.2) (`eq:scales`) for the numerical estimates
in §23.5. The rank condition used to get the last inequality is isolated
in `of_rank`. The chart constraint on λ₀ is used elsewhere. -/
structure Band where
  γ : ℝ
  lambda₀ : ℝ
  gamma : 0 < γ ∧ γ < 1
  positive : 0 < lambda₀
  small : 2 * lambda₀ < γ / 1600

namespace Band

/-- Obtain the required strict margin from (12.2) before choosing d and R. -/
def of_rank {h : ℕ} {γ lambda₀ ε : ℝ} (hh : 2 ≤ h) (hγ : 0 < γ ∧ γ < 1)
    (hpos : 0 < lambda₀) (hε : 0 < ε) (hs : h * (ε + lambda₀) < γ / 1600) : Band where
  γ := γ
  lambda₀ := lambda₀
  gamma := hγ
  positive := hpos
  small := by
    have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
    exact lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_left lambda₀ hε) (by norm_num : (0 : ℝ) < 2))
      ((mul_le_mul_of_nonneg_right hh' (add_pos hε hpos).le).trans_lt hs)

variable (b : Band)

/-- Exponent from §11.1, also used in the common row. -/
def α := 1 - b.γ / 4

/-- Upper endpoint of the receiver exponent range. -/
def upper := b.γ / 1600

/-- Lower endpoint of the receiver exponent range. -/
def lower := b.upper / 2

/-- Parameter τ₁ of (12.2). -/
def τ₁ := b.lower / 10

/-- Width parameter in the interval for s, unrelated to the reading tolerance. -/
def δ := b.lambda₀ / 16

/-- The closed intervals of (12.2). -/
def admits (a s : ℝ) : Prop :=
  a ∈ Set.Icc b.lower b.upper ∧ s ∈ Set.Icc (1 - b.δ) (1 - b.δ / 2)

/-- Numerical conditions (R1)–(R6) of addendum Proposition 2 shared
by the two ranges. The upper cutoffs supply a fixed margin below one. -/
structure Common (a s s₁ sPlus : ℝ) : Prop where
  ordered : a < s
  height : b.α + 10 * b.upper < s
  digits : 6 * b.upper < s
  depth : 1 - 3 * b.upper ≤ s
  shift : 1 + b.upper ≤ 4 * b.upper + s
  difference : a - s ≤ 4 * b.upper - 1
  slope : 6 * b.upper - s ≤ 9 * b.upper - 1
  floor : 7 / 10 < s
  twice : 1 + b.α < 2 * s
  ceiling : s ≤ s₁ ∧ s₁ < sPlus ∧ sPlus < 1

/-- (12.2) and §14.4, addendum Proposition 2 (`prop:range`),
(R1)–(R6). Here the lower endpoint still allows the interval used in S. -/
theorem common {a s s₁ sPlus : ℝ} (ha : a ≤ b.upper)
    (hs : 1 - 3 * b.upper ≤ s) (h₁ : s ≤ s₁)
    (h₂ : s₁ < sPlus) (h₃ : sPlus < 1) : b.Common a s s₁ sPlus := by
  have hg := b.gamma
  refine ⟨?_, ?_, ?_, hs, ?_, ?_, ?_, ?_, ?_, h₁, h₂, h₃⟩ <;>
    simp only [upper, α] at * <;> linarith

/-- (12.2) and §23.5, addendum Proposition 2 (`prop:range`),
the new cutoffs and (R7)–(R9). The strict inequality with 3δ is for
the error after multiplying by the square of the window count. -/
theorem margins {a s : ℝ} (h : b.admits a s) :
    (1 - 3 * b.upper ≤ s ∧ s ≤ 1 - b.δ / 2 ∧
      1 - b.δ / 2 < 1 - b.δ / 4 ∧ 1 - b.δ / 4 < 1) ∧
    1 - b.lower / 2 < s ∧ b.α + 10 * b.upper + b.τ₁ < s ∧
    1 - s < b.lambda₀ ∧ 3 * b.δ < min (b.lower / 2) (2 * b.lambda₀) := by
  have hlo := b.positive
  have hup := b.small
  have hg := b.gamma
  simp only [admits, Set.mem_Icc, lower, upper, α, τ₁, δ, lt_min_iff] at *
  exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The common conditions for the actual range. -/
theorem admitted_common {a s : ℝ} (h : b.admits a s) :
    b.Common a s (1 - b.δ / 2) (1 - b.δ / 4) := by
  obtain ⟨hl, hs, h₁, h₂⟩ := (b.margins h).1
  exact b.common h.1.2 hl hs h₁ h₂

/-- A single lower cutoff in the disk theorem works for the whole closed
interval, §21.2 and addendum Lemma 21(b) (`lem:regime`). -/
theorem beta : ∃ β : ℝ, max (7 / 10) ((1 + b.α) / 2) < β ∧ β < 1 - b.δ := by
  have hu : 0 < b.upper := div_pos b.gamma.1 (by norm_num)
  have hd : 0 < b.δ := div_pos b.positive (by norm_num)
  have h : b.admits b.upper (1 - b.δ) := by
    exact ⟨⟨by unfold lower; linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
  have c := b.admitted_common h
  exact exists_between (max_lt c.floor (by linarith [c.twice]))

/-- The eight exponents in (23.1)–(23.3) and Lemma 22.4, before any
subpower factors. Keeping this list explicit also records the direction
of the bound for the specialized arc at p. -/
def rowExponents (a s : ℝ) : Finset ℝ := by
  classical
  exact {b.α - 1 + 11 * b.upper,
    9 * b.upper - 1, -b.lower, 1 - b.lower / 2 - s,
    a - s + 6 * b.upper, a - 1,
    -s, 1 - s - 2 * b.lambda₀}

/-- The weaker of the two decay rates in §23.5. -/
def decay := min (b.lower / 2) (2 * b.lambda₀)

/-- (23.1)–(23.3) (`eq:rb5`, `eq:ra5`, `eq:rp5`) and
Lemma 22.4, addendum Lemma 21(e) (`lem:regime`). Bound every term by
the worse of the two exponents, before multiplying by window counts. -/
theorem row_le {a s x : ℝ} (h : b.admits a s) (hx : x ∈ b.rowExponents a s) :
    x ≤ b.δ - b.decay := by
  have hd : b.decay ≤ b.lower / 2 := min_le_left _ _
  have hl : b.decay ≤ 2 * b.lambda₀ := min_le_right _ _
  have hg := b.gamma
  have hp := b.positive
  have hu := b.small
  classical
  simp only [rowExponents, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [admits, Set.mem_Icc, lower, upper, α, δ] at *
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith

/-- §23.5, addendum Lemma 21(e) (`lem:regime`). Absorb a
subpower factor and a loss of two powers of the window count using a
fixed strictly negative exponent. The sequences of exponents may vary. -/
theorem tendsto_window_term {k P x u : ℕ → ℝ} {δ D C : ℝ}
    (hk : Tendsto k atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, |P i| ≤ C * k i ^ δ)
    (hx : ∀ᶠ i in atTop, x i ≤ δ - D) (hd : 3 * δ < D) :
    Tendsto (fun i => P i ^ 2 * k i ^ (x i + u i)) atTop (𝓝 0) := by
  let η := (D - 3 * δ) / 2
  have hη : 0 < η := by unfold η; linarith
  have ht : Tendsto (fun i => C ^ 2 * k i ^ (-η)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hη).comp hk).const_mul (C ^ 2)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hk.eventually_ge_atTop 1] with i hi
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [hp, hx, hu.eventually_lt_const hη, hk.eventually_ge_atTop 1]
      with i hP hx' hu' hi
    have hi' : 0 < k i := by linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hP 2
    rw [sq_abs, mul_pow, sq (k i ^ δ), ← Real.rpow_add hi'] at hsq
    calc
      _ ≤ C ^ 2 * k i ^ (δ + δ) * k i ^ (x i + u i) :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hi'.le _)
      _ ≤ C ^ 2 * k i ^ (-η) := by
        rw [mul_assoc, ← Real.rpow_add hi']
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Real.rpow_le_rpow_of_exponent_le hi (by unfold η at *; linarith)

/-- §23.5, addendum Lemma 21(e). This conclusion is uniform in the
choice of one of the eight rows and the two exponents at each scale. -/
theorem row_vanishes {k P a s x u : ℕ → ℝ} {C : ℝ}
    (hk : Tendsto k atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, |P i| ≤ C * k i ^ b.δ)
    (h : ∀ᶠ i in atTop, b.admits (a i) (s i) ∧ x i ∈ b.rowExponents (a i) (s i)) :
    Tendsto (fun i => P i ^ 2 * k i ^ (x i + u i)) atTop (𝓝 0) := by
  obtain ⟨i, hi, _⟩ := h.exists
  exact tendsto_window_term hk hu hp (h.mono fun _ he => b.row_le he.1 he.2)
    (b.margins hi).2.2.2.2

end Band

end

end SectionConjecture.LogBound.Scales
