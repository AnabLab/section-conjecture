import SectionConjecture.LogBound.SeedEstimates.Realization
import SectionConjecture.LogBound.Construction.Disks
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DefectBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms.ArithmeticShiftProofs

/-!
# Seed budgets before the thermal sample

Addendum Proposition 15 and Proof-SeedSquare. Issue the static
recipe before the inputs at scale k. Reserve a positive error for
each source block and a positive cost for each wire. Neither budget
depends on the particular marking, phase or temperature.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open HodgeBounds HodgeBounds.DiagramBounds Seating Arena SeedCompilation
open Construction
open scoped Alphabet

/-- Uniformly over the exponents admitted by the chosen regime,
the inner ball lies in the domain of specialization. -/
theorem eventually_inner (w : Regime) :
    ∀ᶠ k : ℝ in atTop, ∀ e ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) →
      z ∈ specDom (k ^ e) := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr w.upper)
  filter_upwards [eventually_ge_atTop (1 : ℝ), ht.eventually_le_const w.depth]
    with k hk h e he z hz
  have hp := zero_lt_one.trans_le hk
  rw [neg_sub, Real.rpow_sub hp, Real.rpow_one, div_le_iff₀ hp] at h
  have hs := (Real.rpow_le_rpow_of_exponent_le hk he).trans h
  rw [specDom, Metric.mem_closedBall, dist_zero_right]
  exact hz.trans (Real.exp_le_exp.mpr (by linarith [Real.rpow_pos_of_pos hp e]))

variable [Digit] [OriginalSpaceLaws] {B : Type} [Fintype B] (ι : B → Type) [∀ b, Finite (ι b)] (N : ℕ)

/-- The exact invoice used by the two seed estimates, with the
per-block defect allowance η and per-wire cost τ. -/
structure Budget (T J A ε : ℝ) where
  invoice : Invoice ι N
  stage : SeedCompilation.Stage
  room : SeedCompilation.Room
  issued : Issued invoice T J A ε stage room
  η : ℝ
  ηpos : 0 < η
  defect : 2 * T * N * η ≤ stage.δ ^ 2
  τ : ℝ
  τpos : 0 < τ
  tiny : stage.factor * Fintype.card (B × Fin N) * τ ≤ ε/4

omit [Digit] [OriginalSpaceLaws] in
private theorem reserve {x : ℝ} (h : 0 < x) (r : ℝ) : ∃ y : ℝ, 0 < y ∧ r * y ≤ x := by
  let y := x / (|r| + 1)
  refine ⟨y, by unfold y; positivity, ?_⟩
  have hr := (le_abs_self r).trans (le_add_of_nonneg_right (a := |r|) zero_le_one)
  exact (mul_le_mul_of_nonneg_right hr (by unfold y; positivity : 0 ≤ y)).trans
    (mul_div_cancel₀ x (by positivity : |r| + 1 ≠ 0)).le

/-- The temperature bound is chosen before the amplitude, the
arithmetic scale, and the family of markings. -/
theorem budgets [Arena.Facts] {T ε : ℝ} (hT : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ A, Nonempty (Budget ι N T J A ε) := by
  let : ResidueTerms.Claims := ResidueTerms.Claims.holds
  filter_upwards [issue ι N hT he] with J h A
  obtain ⟨v, s, a, hi⟩ := h A
  obtain ⟨η, hη, hδ⟩ := reserve (pow_pos s.δ_pos 2) (2 * T * N)
  obtain ⟨τ, hτ, ht⟩ := reserve (show 0 < ε/4 by positivity)
    (s.factor * Fintype.card (B × Fin N))
  exact ⟨⟨v, s, a, hi, η, hη, hδ, τ, hτ, ht⟩⟩

namespace Budget

variable {ι N} {T J A ε k : ℝ} {R : B → ℕ → Type} {Y : Type} [AddCommGroup Y]
  (d : Budget ι N T J A ε)

/-- Choose the seating plan for the source register, retaining
the same recipe and width bound as the issued invoice. -/
theorem seat [PeriodBounds.Alphabet Y] (hR : ∀ b, Nonempty (R b 0)) (hk : 1 ≤ k)
    (m : SampleProduct ι R Y) (hm : m.src.Fits N k) :
    ∃ p : Plan R N, Ready k m p ∧ (d.invoice.order k m p).recipe = d.invoice.recipe ∧
      width (Y × (d.invoice.order k m p).W) ≤ d.invoice.budget * Real.log k := by
  obtain ⟨p, hp⟩ := available hR m N k
  have h := (hp hk).2 hm
  exact ⟨p, h, d.issued.sign _ _ _ h⟩

/-- A defect bound per block pays for the displacement of the
entire source. This applies separately at every phase. -/
theorem clear [Arena.Facts] {a : Arena} (hT : 0 ≤ T) (hk : 1 ≤ k)
    (hs : d.stage.s ≤ √(Real.log k)) {u : Sources ι R} (h : u.Fits N k)
    {song : BlockStates ι R a} (hb : song.Still T (d.η * Real.log k)) :
    Clear d.stage k u song := by
  have hl := Real.log_nonneg hk
  have he := d.ηpos
  refine ⟨hs, ?_, ?_⟩
  · rw [d.issued.hT]
    exact fun b r g => (hb b r g).caps
  rw [d.issued.hT]
  apply le_of_sq_le_sq _ (mul_nonneg d.stage.δ_pos.le (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hl]
  have hd := (hb.source hT (mul_nonneg he.le hl) u).displacement_id hT
  rw [sub_zero] at hd
  refine hd.trans ?_
  calc
    _ = 2 * T * Nat.card u.J * d.η * Real.log k := by ring
    _ ≤ 2 * T * N * d.η * Real.log k := by
      have hN : (Nat.card u.J : ℝ) ≤ N := Nat.cast_le.mpr h.card
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right d.defect hl

/-- One threshold in k suffices for every marking and source. -/
theorem eventually_large : ∀ᶠ k : ℝ in atTop, 1 ≤ k ∧ d.stage.s ≤ √(Real.log k) :=
  (eventually_ge_atTop _).and
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _)

end Budget
end
end SectionConjecture.LogBound.SeedEstimates
