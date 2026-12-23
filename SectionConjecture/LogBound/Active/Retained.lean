import SectionConjecture.LogBound.Active.Worlds
import SectionConjecture.LogBound.Scales.Rounding

/-!
# Retained rational exponents on the chosen sequence

Section 13 after (12.2) (`eq:scales`). We can choose an arbitrary
interior standard part after seeing the grid. The denominator is the
depth, hence divides its factorial. Both powers are exact integers.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter

namespace SectionConjecture.LogBound.Active

open Scales

noncomputable section

private theorem approx (d : ℕ) (hd : 0 < (d : ℝ)) (x : ℝ) (hx : 0 < x) (h : x < 1) :
    ∃ n : ℕ, n ≤ d ∧ x - (d : ℝ)⁻¹ ≤ (n : ℝ) / d ∧ (n : ℝ) / d ≤ x := by
  refine ⟨⌊x * d⌋₊, ?_, ?_, ?_⟩
  · exact Nat.floor_le_of_le (by nlinarith)
  · rw [le_div_iff₀ hd, sub_mul, inv_mul_cancel₀ hd.ne']
    linarith only [Nat.lt_floor_add_one (x * d)]
  · exact (div_le_iff₀ hd).mpr (Nat.floor_le (by positivity))

def Retained [M : World] (v : ℕ → ℕ) (i : ★ ℕ) (β : ★ ℝ) : Prop :=
  ☆(∃ n : ℕ, n ≤ v i ∧ β = (n : ℝ) / v i)

theorem approximate (v : ℕ → ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Huge (value v i) →
      ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ β : ★ ℝ, Retained v i β ∧ st β = s := by
  eventually M =>
  intro i hi
  have h : ∀ x : ★ ℝ, 0 < x → x < 1 → ∃ β : ★ ℝ,
      Retained v i β ∧ x - (value v i)⁻¹ ≤ β ∧ β ≤ x := by
    intro x hx hu
    have hd := hi.pos
    unfold value at hd ⊢
    unfold Retained
    transfer +merge [hx, hu, hd]
    obtain ⟨n, hn, h₁, h₂⟩ := approx _ hd x hx hu
    exact ⟨_, ⟨n, hn, rfl⟩, h₁, h₂⟩
  intro s hs
  have l := Limited.map_real realEmbed s
  have se := st_map_real (M := M) realEmbed s
  have p : 0 < realEmbed (M := M) s := pos_of_st_pos (se.symm ▸ hs.1)
  have z : realEmbed (M := M) s < 1 := l.lt_of_st_lt Limited.one (by rw [se, st_one]; exact hs.2)
  obtain ⟨β, hb, lo, up⟩ := h _ p z
  have bot := l.sub hi.inv.limited
  have fin := bot.between l lo up
  have lower := bot.st_mono fin lo
  rw [l.st_sub hi.inv.limited, hi.inv.st_zero, sub_zero, se] at lower
  exact ⟨β, hb, le_antisymm ((fin.st_mono l up).trans_eq se) lower⟩

private theorem integral_both {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop}
    (u : Rounded K α P) (i : ℕ) (hd : 0 < (u.depth i : ℝ)) {β : ℝ}
    (hr : ∃ n : ℕ, n ≤ u.depth i ∧ β = (n : ℝ) / u.depth i) :
    ∃ p q : ℕ, (u.k i : ℝ) ^ β = (p : ℝ) ∧ (u.k i : ℝ) ^ (1 - β) = (q : ℝ) := by
  obtain ⟨n, hn, rfl⟩ := hr
  have h : 0 < u.depth i := by exact_mod_cast hd
  obtain ⟨p, hp⟩ := u.integral i n _ h le_rfl
  obtain ⟨q, hq⟩ := u.integral i (u.depth i - n) _ h le_rfl
  refine ⟨p, q, hp, ?_⟩
  rw [Nat.cast_sub hn, sub_div, div_self hd.ne'] at hq
  exact hq

theorem integers {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} (u : Rounded K α P) :
    ∀ᵂ M, ∀ i : ★ ℕ, Huge (value u.depth i) → ∀ β : ★ ℝ, Retained u.depth i β →
      ∃ p q : ★ ℕ, value u.k i ^ β = ☆(p : ℝ) ∧ value u.k i ^ (1 - β) = ☆(q : ℝ) := by
  eventually M =>
  intro i hi β hr
  have hd := hi.pos
  unfold value at hd ⊢
  unfold Retained at hr
  transfer +merge [hd, hr]
  exact integral_both u i hd hr

end

end SectionConjecture.LogBound.Active
