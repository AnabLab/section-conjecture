import SectionConjecture.LogBound.PriceBounds.Cutoffs

/-!
# The same moving and Taylor orders in the finite menu and at the selected mode

Proof-PrescribedRows §§1, 5.4, trmark 296–298 and trchoice 70–72.
At a fixed packet choose the paired cutoffs at the smallest amplitude
of the finite list. Every larger dyadic amplitude uses the same Taylor
order and a power-of-two multiple of that moving order. The half-open
rounding intervals force exactly the same orders if they are selected
again at a physical realization.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceBounds

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Flags

variable {k ε : ℝ} {b j n N : ℕ}

namespace Cutoffs

private theorem separated {c : ℝ} (hc : 0 ≤ c) (h : n < N) :
    2 * (c * 2 ^ n) ≤ c * 2 ^ N := by
  rw [show 2 * (c * 2 ^ n) = c * 2 ^ (n + 1) by rw [pow_succ]; ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hc

/-- The physical counting inequalities, including their two
different strict endpoints, determine both orders uniquely. -/
theorem unique (x y : Cutoffs k ε b j) : x = y := by
  have ht : 0 ≤ temperature b (j + 3) := div_nonneg (tick_pos b).le (by positivity)
  have hm (a c : Cutoffs k ε b j) : a.moving ≤ c.moving := by
    by_contra! h
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_left c.lower (by norm_num : (0 : ℝ) ≤ 2)).trans
      (separated ht h))) a.upper
  have hd (a c : Cutoffs k ε b j) : a.taylor ≤ c.taylor := by
    by_contra! h
    exact (not_lt.mpr ((separated ht h).trans a.taylor_upper)) c.taylor_lower
  have h₁ := le_antisymm (hm x y) (hm y x)
  have h₂ := le_antisymm (hd x y) (hd y x)
  cases x
  cases y
  congr

private theorem dyadic_mul (h : n ≤ N) :
    Amplitude.dyadic N * (2 : ℝ) ^ (N - n) = Amplitude.dyadic n := by
  unfold Amplitude.dyadic
  rw [show (2 : ℝ) ^ N = 2 ^ (N - n) * 2 ^ n by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp

/-- At an earlier mode, multiply the moving order by the ratio
of amplitudes and keep the whole Taylor order. -/
def atMode (x : Cutoffs k (Amplitude.dyadic N) b j) (h : n ≤ N) :
    Cutoffs k (Amplitude.dyadic n) b j where
  moving := x.moving + (N - n)
  taylor := x.taylor
  lower := by
    rw [pow_add, ← mul_assoc, ← dyadic_mul h, mul_right_comm]
    exact mul_le_mul_of_nonneg_right x.lower (by positivity)
  upper := by
    rw [pow_add, ← mul_assoc, ← dyadic_mul h]
    refine (mul_lt_mul_of_pos_right x.upper (by positivity : (0 : ℝ) < 2 ^ (N - n))).trans_eq ?_
    ring
  taylor_lower := x.taylor_lower
  taylor_upper := x.taylor_upper

/-- Equality of the raw gate orders, even if the physical order
was selected after the retained amplitude became known. -/
theorem agree (x : Cutoffs k (Amplitude.dyadic N) b j)
    (y : Cutoffs k (Amplitude.dyadic n) b j) (h : n ≤ N) :
    y.moving + n = x.moving + N ∧ y.taylor = x.taylor := by
  rw [unique y (x.atMode h)]
  exact ⟨by simp only [atMode, Nat.add_assoc, Nat.sub_add_cancel h], rfl⟩

end Cutoffs

/-- A common starting cloud index and the two cutoff choices at
the deepest mode. Only the packet scale and depth are inputs. -/
structure SharedOrders (k : ℝ) (N : ℕ) where
  start : ℕ
  three : 3 ≤ start
  base : ∀ b, start ≤ b → ∀ j, Cutoffs k (Amplitude.dyadic N) b j

namespace SharedOrders

/-- One start works at every replica, before choosing any of its
requests, strikes or further program labels. -/
theorem exists_of_scale (hk : 2 ≤ k) (N : ℕ) : Nonempty (SharedOrders k N) := by
  have ha : 0 < Amplitude.dyadic N := by unfold Amplitude.dyadic; positivity
  obtain ⟨s, hs⟩ := eventually_atTop.1 (cutoffs hk ha)
  exact ⟨⟨max 3 s, le_max_left _ _, fun b hb j =>
    (hs b ((le_max_right _ _).trans hb) j).some⟩⟩

variable (w : SharedOrders k N) (hb : w.start ≤ b) (j : ℕ)

/-- Cutoffs for a prescribed amplitude index of the packet. -/
def mode (h : n ≤ N) : Cutoffs k (Amplitude.dyadic n) b j :=
  (w.base b hb j).atMode h

/-- From level two onward the paired bounds suffice for the
orders of the actual signed comparisons. -/
theorem priced (hk : 2 ≤ k) (h : n ≤ N) (hn : 2 ≤ n) {G : ℝ} (hg : 1 ≤ G) :
    let c := w.mode hb j h
    Orders k b j ((2 : ℝ) ^ c.moving) ((2 : ℝ) ^ c.taylor) (5 * G) :=
  (w.mode hb j h).orders hk hg (dyadic_paired_le hn)

end SharedOrders

end
end SectionConjecture.LogBound.PriceBounds
