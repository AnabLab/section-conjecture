import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.OperandCosts.MovingOffset
import SectionConjecture.LogBound.OperandCosts.SplitOffset
import SectionConjecture.LogBound.OperandCosts.TaylorOffset
import SectionConjecture.LogBound.PriceBounds.LocalTransport

/-!
# Slopes and offsets of the additive terminal steps

Trchoice 61–107 and Addendum Proposition 44. An endpoint diagonal
keeps the slope and multiplies the centre offset by the root order
and the Taylor width. The two extra diagonal charges of a ramp are
paid from the moving order, after separating the fixed frame.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Arith
open PadicSchanuel FourierFrames Polylogarithm ScalarGates FullRows
open LocalEstimates.Facet (rate_abs_log)
open OperandCosts
open scoped Classical BigOperators

variable {L K : Type} [Field K] [NumberField K] {e : L → ℕ+}

/-- Enlarging the budget for repeated actions scales only the offset
and the poles. -/
theorem dilate_offset (s : GrowthBudget K e) (n : ℕ) :
    (s.dilate n).offset = n * s.offset := by
  simp only [GrowthBudget.offset, GrowthBudget.dilate_b, ← Finset.mul_expect,
    tsum_mul_left]

private theorem puff_offset (s : GrowthBudget K e) (a : ℝ) (ha : 0 ≤ a) :
    (s.puff a).offset = s.offset + a := by
  have h : s.puff a = s.merge ((0 : GrowthBudget K e).puff a) := by
    apply GrowthBudget.ext
    · simp
    · funext v σ
      simp
    · have hz : 0 ≤ s.h := s.h_nonneg
      simp only [GrowthBudget.puff_h, GrowthBudget.merge_h, GrowthBudget.zero_h,
        sup_eq_left.mpr hz]
  rw [h, offset_merge]
  simp [GrowthBudget.offset, GrowthBudget.puff_b, max_eq_left ha]

/-- Full contribution of the two endpoint changes of coordinates. -/
theorem price_offset (D n : ℕ) (s left right : GrowthBudget K e) :
    (price D n s left right).offset =
      s.offset + n * (D : ℝ) * (left.offset + right.offset) + 4 * D := by
  rw [price, offset_merge, offset_merge, modePrice, modePrice,
    puff_offset _ _ (by positivity), puff_offset _ _ (by positivity),
    dilate_offset, dilate_offset, Nat.cast_mul]
  ring

private theorem constant_offset (e : L → ℕ+) (a : K) :
    (scalarBudget e {a}).offset ≤ 2 * height a := by
  simpa only [GrowthBudget.offset, scalarBudget, Finset.sum_singleton] using
    (rate_abs_log a).total


/-- Exchanging the endpoints keeps the diagonal charges unchanged. -/
theorem price_swap (D n : ℕ) (s left right : GrowthBudget K e) :
    price D n s left right = price D n s right left := by
  unfold price
  rw [GrowthBudget.merge_comm s (modePrice D n left), ← GrowthBudget.merge_assoc,
    GrowthBudget.merge_comm (modePrice D n right) (modePrice D n left),
    GrowthBudget.merge_assoc, GrowthBudget.merge_comm (modePrice D n right) s]

/-- Additive pure motion for a pair of constant centre roots. -/
def constantFare (e : L → ℕ+) (n D : ℕ) [NeZero n] (a b : Kˣ) :=
  price D n (pureBudget K e n D a b) (scalarBudget e {(a : K)}) (scalarBudget e {(b : K)})

/-- Constant centre roots have neither slopes nor poles. -/
theorem constantFare_regular (e : L → ℕ+) (n D : ℕ) [NeZero n] (a b : Kˣ) :
    (constantFare e n D a b).m = 0 ∧ (constantFare e n D a b).h = 0 := by
  constructor
  · ext
    simp [constantFare, price, modePrice, scalarBudget, pureBudget]
  · ext v σ l
    simp [constantFare, price, modePrice, scalarBudget, pureBudget]

/-- The two diagonal changes add at most six Taylor allowances to
the existing estimate on the pure motion. -/
theorem constantFare_offset (e : L → ℕ+) (n D : ℕ) [NeZero n] (a b : Kˣ)
    {k : ℝ} (hk : 2 ≤ k) (hn : Real.log n ≤ k)
    (ha : (n : ℝ) * height (a : K) ≤ k) (hb : (n : ℝ) * height (b : K) ≤ k) :
    (constantFare e n D a b).offset ≤ 70 * ((1 + (D : ℝ)) * k) := by
  have step (z : Kˣ) (hz : (n : ℝ) * height (z : K) ≤ k) :
      (n : ℝ) * (scalarBudget e {(z : K)}).offset ≤ 2 * k := by
    refine (mul_le_mul_of_nonneg_left (constant_offset e (z : K)) (Nat.cast_nonneg n)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hz zero_le_two
  rw [constantFare, price_offset]
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  linarith only [pureBudget_offset_le e n D a b hk hn ha hb, hk, hD,
    mul_le_mul_of_nonneg_left (add_le_add (step a ha) (step b hb)) hD,
    mul_le_mul_of_nonneg_left hk hD]

variable [DecidableEq L]

/-- The monomial ramp retains exactly the original slopes. -/
theorem rampPrice_h (D : ℕ) (x y : L) (j n : ℕ) (s : GrowthBudget K e) :
    (rampPrice D x y j n s).h = s.h := by
  change 0 ⊔ (s.h ⊔ 0) = s.h
  have hz : 0 ≤ s.h := s.h_nonneg
  rw [sup_eq_left.mpr hz, sup_eq_right.mpr hz]

/-- The monomial roots have no coefficient charge. -/
theorem rampPrice_offset (D : ℕ) (x y : L) (j n : ℕ) (s : GrowthBudget K e) :
    (rampPrice D x y j n s).offset = s.offset + 4 * D := by
  have zero (u : L) : (rootPrice K e u j).offset = 0 := by
    simp [rootPrice, GrowthBudget.offset]
  rw [rampPrice, price_offset, zero, zero, add_zero, mul_zero, add_zero]

/-- Separate any previously identified fixed part before charging
the root diagonals. -/
theorem rampPrice_merge (D : ℕ) (x y : L) (j n : ℕ) (f s : GrowthBudget K e) :
    rampPrice D x y j n (f.merge s) = f.merge (rampPrice D x y j n s) := by
  simp only [rampPrice, price, GrowthBudget.merge_assoc]
  rw [← GrowthBudget.merge_assoc, GrowthBudget.merge_comm _ f, GrowthBudget.merge_assoc]

/-- A midpoint transport from the unit centre, in additive coordinates. -/
def midpoint (e : L → ℕ+) (n D : ℕ) (t : L) (θ ρ : K) :=
  price D n (pureMidBudget K e n D t θ ρ) 0 (midPrice e t n θ ρ)

/-- Only the time slot contributes to the slope of the midpoint. -/
theorem midpoint_h (e : L → ℕ+) (n D : ℕ) (t : L) (θ ρ : K) :
    (midpoint e n D t θ ρ).h = (pureMidBudget K e n D t θ ρ).h := by
  let s := pureMidBudget K e n D t θ ρ
  change s.h ⊔ (s.h ⊔ 0) = s.h
  have hz : 0 ≤ s.h := s.h_nonneg
  rw [sup_eq_left.mpr hz, sup_idem]

/-- The slope estimate does not charge the root or the inverse twice. -/
theorem midpoint_slope (e : L → ℕ+) (n D : ℕ) (t : L) (θ ρ : K) (l : L) :
    (midpoint e n D t θ ρ).slope l ≤
      (Pi.single t (10 * (1 + Real.log n) + 2 * height (1 + θ)) : L → ℝ) l := by
  rw [GrowthBudget.slope, midpoint_h]
  exact pureMidBudget_slope_le e n D t θ ρ l

/-- The additive midpoint has no poles. -/
theorem midpoint_m (e : L → ℕ+) (n D : ℕ) (t : L) (θ ρ : K) :
    (midpoint e n D t θ ρ).m = 0 := by
  ext
  simp [midpoint, price, modePrice, midPrice, scalarBudget, pureMidBudget]

/-- Apply the height hypothesis to the unrooted midpoint. -/
theorem midpoint_offset (e : L → ℕ+) (n D : ℕ) [NeZero n] (t : L) (θ ρ : K)
    {k : ℝ} (hk : 2 ≤ k) (hn : Real.log n ≤ k) (hρ : height (ρ ^ n) ≤ k) :
    (midpoint e n D t θ ρ).offset ≤ 70 * ((1 + (D : ℝ)) * k) := by
  have hp : (midPrice e t n θ ρ).offset =
      (scalarBudget e {ρ}).offset + 1 / n :=
    puff_offset _ _ (by positivity)
  have hb : (n : ℝ) * (midPrice e t n θ ρ).offset ≤ 2 * k + 1 := by
    rw [hp, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    refine add_le_add ((mul_le_mul_of_nonneg_left (constant_offset e ρ)
      (Nat.cast_nonneg _)).trans ?_) le_rfl
    rw [mul_left_comm, ← height_pow]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  have hz : (0 : GrowthBudget K e).offset = 0 := by simp [GrowthBudget.offset]
  rw [midpoint, price_offset, hz, zero_add]
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hm := pureMidBudget_offset_le e n D t θ ρ hk hn hρ
  linarith only [hm, mul_le_mul_of_nonneg_left hb hD, mul_le_mul_of_nonneg_left hk hD, hk, hD]

/-- The additive fare from a constant centre to a variable centre, including both
endpoint diagonals (trchoice 61–107 and Proof-OrdinaryRun §3). -/
def variableFare (e : L → ℕ+) (n D : ℕ) (a : Kˣ) (t : L) (k : ℕ) :
    GrowthBudget K e :=
  price D n (pureVarBudget K e n D a t k (Int.natCast_nonneg k))
    (scalarBudget e {(a : K)}) (rootPrice K e t k)

/-- The diagonal changes and the permutations leave the original slopes intact. -/
theorem variableFare_h (e : L → ℕ+) (n D : ℕ) (a : Kˣ) (t : L) (k : ℕ) :
    (variableFare e n D a t k).h = (pureVarBudget K e n D a t k (Int.natCast_nonneg k)).h := by
  let s := pureVarBudget K e n D a t k (Int.natCast_nonneg k)
  change 0 ⊔ (s.h ⊔ 0) = s.h
  have hz : 0 ≤ s.h := s.h_nonneg
  rw [sup_eq_left.mpr hz, sup_eq_right.mpr hz]

/-- The extra diagonal contributes exactly one Taylor order at the variable
endpoint. In original time units the full pole is therefore `1 + 3 * D`. -/
theorem variableFare_m (e : L → ℕ+) {n : ℕ} (D : ℕ) (a : Kˣ) (t : L) {k : ℕ}
    (hk : n * k = (e t : ℕ)) :
    (variableFare e n D a t k).m = Pi.single t ((1 + 3 * (D : ℤ)) * (e t : ℤ)) := by
  have h : (n : ℤ) * k = (e t : ℤ) := by exact_mod_cast hk
  ext i
  by_cases hi : i = t
  · subst i
    simp [variableFare, price, modePrice, rootPrice, scalarBudget, pureVarBudget]
    linear_combination (D + 1 : ℤ) * h
  · simp [variableFare, price, modePrice, rootPrice, scalarBudget, pureVarBudget,
      Pi.single_eq_of_ne hi]

/-- Use the same offset bound as for the other pure steps. The time depth
controls the root order, and the original time exponent is exactly one. -/
theorem variableFare_offset (e : L → ℕ+) {n : ℕ} (D : ℕ) (a : Kˣ) (t : L)
    {k : ℕ} (hk : n * k = (e t : ℕ)) {H : ℝ} (hH : 2 ≤ H)
    (he : Real.log (e t : ℕ) ≤ H) (ha : height ((a : K) ^ n) ≤ H) :
    (variableFare e n D a t k).offset ≤ 70 * ((1 + (D : ℝ)) * H) := by
  have hn : Real.log n ≤ H := by
    have le := Nat.le_of_dvd (e t).pos (show n ∣ (e t : ℕ) from ⟨k, hk.symm⟩)
    have pos : 0 < n := Nat.pos_of_ne_zero fun eq =>
      (e t).ne_zero (by rw [← hk, eq, zero_mul])
    exact (Real.log_le_log (by positivity) (by exact_mod_cast le)).trans he
  have hexp : |(n : ℝ) * ((k : ℤ) : ℝ)| / (e t : ℕ) ≤ H := by
    rw [Int.cast_natCast, ← Nat.cast_mul, hk, Nat.abs_cast, div_self (by positivity)]
    exact one_le_two.trans hH
  rw [height_pow] at ha
  have hb : (n : ℝ) * (scalarBudget e {(a : K)}).offset ≤ 2 * H := by
    refine (mul_le_mul_of_nonneg_left (constant_offset e (a : K)) (Nat.cast_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha zero_le_two
  have hz : (rootPrice K e t k).offset = 0 := by simp [rootPrice, GrowthBudget.offset]
  rw [variableFare, price_offset, hz, add_zero]
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hv := pureVarBudget_offset_le e n D a t k (Int.natCast_nonneg k) hH hn he ha hexp
  linarith only [hv, mul_le_mul_of_nonneg_left hb hD, mul_le_mul_of_nonneg_left hH hD, hH, hD]

/-- The fixed frame charge after normalising each root exponent.
It is independent of the width and of the coefficient field. -/
def frameBound (n : ℕ) [NeZero n] (A : Type) [Fintype A] : ℝ :=
  2 * (Fintype.card (A × ZMod n) + 1) * (1 + Real.log n) +
    (2 * (Fintype.card A * Real.log (archConst n * (1 + n)) +
      Fintype.card (A × ZMod n) * Real.log n + Real.log n) + (1 + 1))

/-- Separate the fixed frame of the ramp. At the actual paired
cutoff the moving allowance pays both additive diagonals. -/
theorem rampPrice_split {k H g : ℝ} {m b r : ℕ}
    (c : PriceBounds.Cutoffs k (Flags.Amplitude.dyadic m) b r)
    (hk : 2 ≤ k) (hm : (2 : ℝ) ^ m ≤ k)
    (x y : L) (j n : ℕ) [NeZero n] (A : Type) [Fintype A] (w : GrowthBudget K e)
    (hx : n * j = (e x : ℕ)) (hy : n * j = (e y : ℕ))
    (hw : ∀ v σ, w.b v σ = unitCost v n A (2 ^ c.taylor) (e x) (e y) j j)
    (hg : 0 ≤ g) (hH : 1 ≤ H)
    (hmesh : 2 * (1 + Real.log (e x : ℕ)) + 2 * (1 + Real.log (e y : ℕ)) +
      Real.log 2 + 7 ≤ g * H) :
    let ramp := rampPrice (2 ^ c.taylor) x y j n w
    ∃ fixed moving : GrowthBudget K e, ramp = fixed.merge moving ∧
      fixed.h = 0 ∧ moving.h = ramp.h ∧ fixed.offset ≤ frameBound n A ∧
      moving.offset ≤ (g + 4) * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) := by
  intro ramp
  obtain ⟨f, u, he, _, hf, _, hu, hf₀, hu₀⟩ :=
    exists_moving_budget_split w n (2 ^ c.taylor) A x y j j hw (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))) hg hmesh
  refine ⟨f, rampPrice (2 ^ c.taylor) x y j n u, ?_, hf, ?_, ?_, ?_⟩
  · unfold ramp
    rw [he, rampPrice_merge]
  · unfold ramp
    rw [rampPrice_h, rampPrice_h, hu]
  · have eq (l : L) (hl : n * j = (e l : ℕ)) :
        |(n * (j : ℤ) : ℝ)| / (e l : ℕ) = 1 := by
      rw [Int.cast_natCast, ← Nat.cast_mul, hl, abs_of_nonneg (Nat.cast_nonneg _),
        div_self (by positivity)]
    rw [eq x hx, eq y hy] at hf₀
    exact hf₀
  · rw [rampPrice_offset]
    push_cast at hu₀ ⊢
    have hd : (2 : ℝ) ^ c.taylor ≤ 2 ^ c.moving := by
      refine le_trans ?_ (c.taylor_le_moving hk hm)
      nlinarith [show 0 ≤ (2 : ℝ) ^ c.taylor by positivity]
    have hlog := Real.log_le_log (show 0 < 2 * (2 : ℝ) ^ c.taylor by positivity)
      (mul_le_mul_of_nonneg_left hd zero_le_two)
    have hl : 0 ≤ Real.log (2 * (2 : ℝ) ^ c.moving) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two))
    have hm₀ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right hd (zero_le_one.trans hH)) hlog) hg
    linarith only [hu₀, hm₀, hl, hd, mul_le_mul_of_nonneg_left hH
      (show 0 ≤ (2 : ℝ) ^ c.moving by positivity)]

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
