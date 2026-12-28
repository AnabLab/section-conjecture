import SectionConjecture.LogBound.MarkedCharts.SeedOrders
import SectionConjecture.LogBound.PriceBounds.Rates
import SectionConjecture.LogBound.TorusLevels.IssuePrices

/-!
# Common precision for the input frames of all five tests

Trmark 189–219, 305–319. The precision loss of a cleared lattice
is fixed before the level. Include every independent input, even
for an operand that makes no use of that factor. The common order
uses the full seed index, independently of the occurrence map.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.SeedFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Schanuel Circuit Seating
open scoped Alphabet
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {S Λ : Type} [Fintype S] {W : S → Hall} (F : SeedFamily W Λ)

/-- Every bin at the reserved count is covered at the same scale.
The bound includes the depth of its shifted lattice and the bottom
levels, and does not need a surjective assignment of occurrences. -/
theorem seat_orders (B : Scales.Band) (N b₀ : ℕ) {I : Type} [Finite I] (m n : I → ℕ)
    (heightBound : ∀ (N bottom : ℕ),
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k : ℝ, 1 ≤ k →
      let top := bottom + ⌈(N : ℝ) * Real.log k⌉₊
      (∀ n v : ℕ, v ≤ bottom → (n : ℝ) ≤ (N : ℝ) * Real.log k → n + v ≤ top) ∧
      ∀ H : ℝ, PriceBounds.ordinary B k ≤ H →
        Real.log ((F.orderUpTo top).val : ℝ) ≤ a * H) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k : ℝ, 1 ≤ k →
      ∃ top : ℕ, b₀ ≤ top ∧
        (∀ {Z : Type} {R : Z → ℕ → Type} (p : Plan R N), p.Fits k →
          ∀ z, (p.bin z).r.len ≤ top ∧
            ∀ i, (p.bin z).r.len + (↑(m i * n i) : ℤ_[2]).valuation ≤ top) ∧
        (∀ s : S, ∀ j ≤ top, Nat.card (GL (F.frames s).I (ZMod (2 ^ j))) ∣
          (F.orderUpTo top).val) ∧
        (∃ b : ℕ, (F.orderUpTo top).val ∣ (SeedFrames.bottomProduct F.frames 1).val * 2 ^ b) ∧
        ∀ H : ℝ, PriceBounds.ordinary B k ≤ H →
          Real.log ((F.orderUpTo top).val : ℝ) ≤ a * H := by
  let v (i : I) := (↑(m i * n i) : ℤ_[2]).valuation
  obtain ⟨d, hd⟩ := (Set.finite_range v).bddAbove
  obtain ⟨a, ha, bound⟩ := heightBound N (max b₀ d)
  refine ⟨a, ha, fun k hk => ?_⟩
  let top := max b₀ d + ⌈(N : ℝ) * Real.log k⌉₊
  have h₀ : b₀ ≤ top := (le_max_left _ _).trans (Nat.le_add_right ..)
  obtain ⟨levels, height⟩ := bound k hk
  refine ⟨top, h₀, ?_, ?_, F.orderUpTo_dvd_two_pow top, height⟩
  · intro Z R p hp z
    exact ⟨levels _ 0 (Nat.zero_le _) (hp z), fun i =>
      levels _ _ ((hd ⟨i, rfl⟩).trans (le_max_right _ _)) (hp z)⟩
  · intro s j hj
    exact (⟨F.frames, id⟩ : SeedFamily W S).dvd_orderUpTo s hj

end SectionConjecture.LogBound.MarkedCharts.SeedFamily
