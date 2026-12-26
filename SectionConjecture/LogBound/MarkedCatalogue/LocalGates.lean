import SectionConjecture.LogBound.MarkedCatalogue.GateDepths
import SectionConjecture.LogBound.PriceBounds.LocalTransport
import SectionConjecture.LogBound.ScalarGates.TimeCost

/-!
# The local costs of an unsigned lead block

Proof-InternalSpecialization §8 and Addendum Proposition 44. Work
at the request embedding. Keep the fixed contributions separate
from the moving order and the time pole in the Taylor transport.
The local slopes of a merged budget are maxima, while its offsets
and its integral poles add.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PriceRows FullRows CostedLists PriceBounds Scales

attribute [local instance] fintype field number

variable {k : ℝ} {hk : 2 ≤ k} {b j h o m : ℕ} {M : ℝ}
  (v : GateBlock hk b j h o M) {E : Envelope} {B : Band}
  {a s g C₁ C₂ A W x : ℝ} {p : Nat.Primes} {τ : qbar →+* ℂ_[p.val]}
  {c : Cutoffs k (Flags.Amplitude.dyadic m) b j}

/-- Local estimates on the moving and remaining parts of the
budget. The rate allotted to transport can pay for fixed nonunits
at each Taylor step. The poles here are in root coordinates. -/
structure LocalCosts (B : Band) (s g C₁ C₂ : ℝ)
    (c : Cutoffs k (Flags.Amplitude.dyadic m) b j) (p : Nat.Primes)
    (τ : qbar →+* ℂ_[p.val]) where
  u : GrowthBudget v.K v.e
  w : GrowthBudget v.K v.e
  budget : v.s = u.merge w
  time : v.L
  errors : Set v.L
  distinct : time ∉ errors
  regular : ∀ l ∈ errors, u.m l = 0 ∧ w.m l = 0
  stationary : u.m time = 0
  steps : ℝ
  nonneg : 0 ≤ steps
  small : 15 * steps ≤ k
  transport : (w.m time : ℝ) ≤ v.e time * (steps * (1 + 2 * 2 ^ c.taylor))
  zero : u.h p (τ.comp v.ι) time = 0 ∧ w.h p (τ.comp v.ι) time = 0
  slopes : ∀ l, l ≠ time →
    u.h p (τ.comp v.ι) l + 1 ≤ 5 * g * ordinary B k ∧
    w.h p (τ.comp v.ι) l + 1 ≤ 5 * g * ordinary B k
  depths : ∀ l, l ≠ time → k ^ s ≤ v.S l ∨ k ≤ 5 * g * v.S l
  G₁ : ℝ
  G₂ : ℝ
  positive : 0 ≤ G₂
  rate : G₁ + G₂ ≤ g
  moving : u.b p (τ.comp v.ι) ≤ C₁ + G₁ * (2 ^ c.moving * ordinary B k +
    Real.log (2 * 2 ^ c.moving))
  remaining : w.b p (τ.comp v.ι) ≤ C₂ + G₂ * ((1 + 2 ^ c.taylor) * k)

namespace LocalCosts

variable {v} (l : v.LocalCosts B s g C₁ C₂ c p τ)

/-- Take the remaining budget from a product of pure time steps.
The other gates carry the off-time slopes. A bound on the sum of
the original centre costs suffices, with no dependence on their
root orders or on the number of Taylor coefficients. -/
def of_transport (u w : GrowthBudget v.K v.e) (hb : v.s = u.merge w)
    (t : v.L) (err : Set v.L) (hd : t ∉ err)
    (he : ∀ i ∈ err, u.m i = 0) (ht : u.m t = 0)
    (hz : u.h p (τ.comp v.ι) t = 0) (hg : 1 ≤ g)
    (hs : ∀ i, i ≠ t → u.h p (τ.comp v.ι) i + 1 ≤ 5 * g * ordinary B k)
    (hS : ∀ i, i ≠ t → k ^ s ≤ v.S i ∨ k ≤ 5 * g * v.S i)
    {n C G₁ G₂ : ℝ} (hn : 0 ≤ n) (hn' : 15 * n ≤ k)
    (h : ScalarGates.TimeCost (p := p) (τ.comp v.ι) t (2 ^ c.taylor) n C w)
    (hG : G₁ + G₂ ≤ g) (hG₂ : 0 ≤ G₂) (hC : C ≤ G₂ * k)
    (hu : u.b p (τ.comp v.ι) ≤ C₁ + G₁ *
      (2 ^ c.moving * ordinary B k + Real.log (2 * 2 ^ c.moving))) :
    v.LocalCosts B s g C₁ 0 c p τ where
  u := u
  w := w
  budget := hb
  time := t
  errors := err
  distinct := hd
  regular i hi := ⟨he i hi, h.regular i (fun h => hd (h ▸ hi))⟩
  stationary := ht
  steps := n
  nonneg := hn
  small := hn'
  transport := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h.pole
  zero := ⟨hz, by rw [h.slope, Pi.zero_apply]⟩
  slopes i hi := by
    refine ⟨hs i hi, ?_⟩
    rw [h.slope, Pi.zero_apply, zero_add]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (ordinary_one B (by linarith))
  depths := hS
  G₁ := G₁
  G₂ := G₂
  positive := hG₂
  rate := hG
  moving := hu
  remaining := by
    have hw := h.offset
    push_cast at hw
    rw [zero_add, mul_comm (1 + _), ← mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_right hC (by positivity))

include l in
/-- The fixed part of the offset is independent of both orders.
Only the moving order remains in the variable part. -/
theorem offset (hm : (2 : ℝ) ^ m ≤ k) :
    v.s.b p (τ.comp v.ι) ≤ C₁ + C₂ + 5 * g / 5 *
      (2 ^ c.moving * ordinary B k + Real.log (2 * 2 ^ c.moving)) := by
  have hD : 1 ≤ (2 : ℝ) ^ c.moving := one_le_pow₀ (by norm_num)
  have hH := ordinary_one B (by linarith : 1 ≤ k)
  have hlog := Real.log_nonneg (by linarith : 1 ≤ 2 * (2 : ℝ) ^ c.moving)
  let z := (2 : ℝ) ^ c.moving * ordinary B k + Real.log (2 * 2 ^ c.moving)
  have hDz : (2 : ℝ) ^ c.moving ≤ z :=
    (le_mul_of_one_le_right (by positivity) hH).trans (le_add_of_nonneg_right hlog)
  have hw := mul_le_mul_of_nonneg_left ((c.taylor_le_moving hk hm).trans hDz) l.positive
  have hg := mul_le_mul_of_nonneg_right l.rate (le_trans (by positivity) hDz)
  rw [l.budget, GrowthBudget.merge_b, Pi.add_apply, Pi.add_apply]
  unfold z at hw hg
  linarith only [l.moving, l.remaining, hw, hg]

/-- At most one plus twice the Taylor order per transport. The
root order cancels only after returning to the original variable. -/
theorem order :
    (v.s.m l.time : ℝ) ≤ v.e l.time * (3 * l.steps * 2 ^ c.taylor) := by
  rw [l.budget, GrowthBudget.merge_m, Pi.add_apply, l.stationary, zero_add]
  have ht : 1 ≤ (2 : ℝ) ^ c.taylor := one_le_pow₀ (by norm_num)
  refine l.transport.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [mul_le_mul_of_nonneg_left ht l.nonneg]

/-- Local receiver input for the original block at a strike.
The same rational list works for every label and embedding. -/
def lead (hf : v.N ≤ E.F) (hx : |x| ≤ M) (ha : B.admits a s)
    (ho : Orders k b j ((2 : ℝ) ^ c.moving) ((2 : ℝ) ^ c.taylor) (5 * g))
    (hm : (2 : ℝ) ^ m ≤ k) :
    ((v.capped hf).marked A W hx).LeadGates B s (5 * g) E.F p E.pivots (C₁ + C₂) τ where
  D := 2 ^ c.moving
  T := 2 ^ c.taylor
  orders := ho
  format := hf
  scalar := rfl
  rational := MarkedRows.rational_of_format hf
  time := l.time
  errors := l.errors
  distinct := l.distinct
  regular i hi := by
    change v.L at i
    change v.s.m i = 0
    rw [l.budget, GrowthBudget.merge_m, Pi.add_apply, (l.regular i hi).1,
      (l.regular i hi).2, zero_add]
  pole := 3 * l.steps
  pole_le := by linarith only [l.small]
  order := l.order
  zero := by
    change v.s.h p (τ.comp v.ι) l.time = 0
    simp only [l.budget, GrowthBudget.merge_h, Pi.sup_apply, l.zero.1, l.zero.2, sup_idem]
  slopes i hi := by
    change v.L at i
    change v.s.h p (τ.comp v.ι) i + 1 ≤ _
    rw [l.budget, GrowthBudget.merge_h, Pi.sup_apply, Pi.sup_apply, Pi.sup_apply,
      ← max_add_add_right]
    exact max_le (l.slopes i hi).1 (l.slopes i hi).2
  depths i hi := by
    change v.L at i
    rcases l.depths i hi with hd | hd
    · exact hd.trans (le_mul_of_one_le_left (v.depth i).le ho.factor)
    · have hs := (B.margins ha).1
      have hs' : s ≤ 1 := by linarith only [hs.2.1, hs.2.2.1, hs.2.2.2]
      have hks := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ k) hs'
      rw [Real.rpow_one] at hks
      exact hks.trans hd
  gate := l.offset hm

end LocalCosts
end
end SectionConjecture.LogBound.SignedSamples.GateBlock
