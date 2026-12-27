import SectionConjecture.LogBound.SeedEstimates.CircleLocal

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds Schanuel Circuit HodgeBounds
open Nonstandard Grid Wire MarkedWires
open scoped Alphabet

variable {B J : Type} [Finite J] {I : B → Type} {R : B → ℕ → Type}
  {W : J → Type} [∀ j, Finite (W j)]

/-- On finitely many seats the squared distance of two samples is at most
the number of seats times the squared error of a single seat. -/
private theorem dist_sample_le [Arena.Facts] {a : Arena} {Y : Type} [AddCommGroup Y]
    {K : J → Region} (v : ∀ j, SamplePages.Block I R (W j) (K j))
    (p : DigitWindows.Pattern (∀ j, panel (W j) (K j)) Y) (T : ℝ) (x y : BlockStates I R a) :
    dist ((SamplePages.sample v p).sample T x) ((SamplePages.sample v p).sample T y) = 0 ∨
      ∃ j, dist ((SamplePages.sample v p).sample T x) ((SamplePages.sample v p).sample T y) ^ 2 ≤
        Nat.card J * (v j).error x y ^ 2 := by
  have := Fintype.ofFinite J
  have h := SamplePages.dist_sample v T x y p
  rcases isEmpty_or_nonempty J with hJ | hJ
  · left
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))
  · right
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => (v j).error x y ^ 2)
      Finset.univ_nonempty
    refine ⟨j, h.trans ?_⟩
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hj i (Finset.mem_univ i)

/-- Errors at every internal seat that are negligible against the
square root of the scale give nearby displayed pages. -/
private theorem near_displayed : ∀ᵂ M, ∀ {ρ : ★ℝ} {a : ★ Arena} {A : Wire}
    {K : ★(J → Region)} (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X)) (T : ★ℝ)
    (b : ★ CentralBand) (w : ★ℕ) (D : Ix) (f : Grid.Pattern A (before b w D))
    (x y : ★(BlockStates I R a)), 0 ≤ ρ →
    (∀ j : ★ J, Tiny ((☆((v j).error x y) : ★ℝ) / sSqrt ρ)) →
    Near ρ (displayed v e T b w D f x) (displayed v e T b w D f y) := by
  eventually M =>
  intro ρ a A K v e T b w D f x y hρ h
  have key : (displayed v e T b w D f x).rd (displayed v e T b w D f y) = 0 ∨
      ∃ j : ★ J, (displayed v e T b w D f x).rd (displayed v e T b w D f y) ^ 2 ≤
        ☆((Nat.card J : ℝ)) * ☆((v j).error x y) ^ 2 := by
    unfold Wire.Register.rd displayed
    transfer
    let := Arena.Facts.holds
    exact dist_sample_le v _ T x y
  have c : Limited ☆((Nat.card J : ℝ)) := ‡(limited_fixed (Nat.card J : ℝ))
  unfold Near
  rcases key with h0 | ⟨j, hj⟩
  · rw [h0, zero_div]
    exact Tiny.zero
  · rw [← tiny_sq_div hρ]
    refine tiny_div_of_le (sq_nonneg _) hj ?_
    rw [mul_div_assoc]
    exact c.mul_tiny ((tiny_sq_div hρ).mpr (h j))

/-- On a fixed moving page, negligible errors in the selected feeds at
one lift give the proximity required by the local circle comparison. -/
theorem near_displayed_of_seed_errors : ∀ᵂ M, ∀ [BandRules M] {k β : ★ℝ}
    {a : ★ Arena} {A : Wire} {K : ★(J → Region)}
    (v : ★(∀ j, SamplePages.Block I R (W j) (K j)))
    (e : ★((∀ j, panel (W j) (K j)) ≃+ A.X)) (T : ★ℝ)
    (b : ★ CentralBand) (w : ★ℕ) (D : Ix) (f : Grid.Pattern A (before b w D))
    {L Θ : Type} (z : L → ★ℂ) (song : L → ★(BlockStates I R a))
    (actual : ★ℂ → Θ → ★(BlockStates I R a)),
    0 < sLog k →
    (∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ, ∃ l, z l = s ∧
      ∀ j : ★ J, Tiny ((☆((v j).error ⬡(song l) ⬡(actual s θ)) : ★ℝ) / sSqrt (sLog k))) →
    ∀ s, cnorm s = sExp (-(k ^ β)) → ∀ θ, ∃ l, z l = s ∧
      Grid.Near (sLog k) (displayed v e T b w D f (song l))
        (displayed v e T b w D f (actual s θ)) := by
  eventually M =>
  intro _ k β a A K v e T b w D f L Θ z song actual hk h s hs θ
  obtain ⟨l, hl, small⟩ := h s hs θ
  exact ⟨l, hl, ‡(near_displayed (I := I) (R := R) (W := W)) v e T b w D f (song l)
    (actual s θ) hk.le small⟩

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
