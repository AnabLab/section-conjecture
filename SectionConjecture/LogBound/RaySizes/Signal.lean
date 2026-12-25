import SectionConjecture.LogBound.RaySizes.Five
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits

/-!
# Raw and normalized anchor costs with dyadic replication

Sections 16 and 20 (trmark.tex, lines 73–83). In cloud units
there are 2^l replicas. Each moves a single top by k T t and
therefore contributes half the square of this amount per unit
of log size. Divide by the pinned uSig with the same k, l and
cap width T.
-/

namespace SectionConjecture.LogBound.RaySizes

noncomputable section
open Flags
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} {D : Chain A}
    {c : Chart A n} {p q : Profile}

open OAI.NumberTheory.Transcendence.PeriodBounds

/-- The unnormalized factor multiplying the logarithmic speed. -/
def raw (k T t : ℝ) (l : ℕ) : ℝ := 2 ^ l * (k * T * t) ^ 2 / 2

/-- At `k = w`, `T = w / 2` and `l = m + 4`, the signal scale `uSig` is the receiver unit
`signal (w ^ 2) m` of `PriceRows.units` (trmark.tex 68–83; blueprint `Proof-ReceiverUnits.md`). -/
theorem uSig_half {w : ℝ} (hw : 0 < w) (m : ℕ) :
    uSig w (m + 4) (w / 2) = signal (w ^ 2) m := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √(Real.log (w ^ 2)) = √2 * √(Real.log w) := by
    rw [Real.log_pow, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
  have h0 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [uSig, uMac, signal, hs]
  field_simp
  ring_nf
  rw [show (√2 : ℝ) ^ 4 = √2 ^ 2 * √2 ^ 2 by ring, h2]
  ring

/-- The squared reading at the cold anchor. -/
def cost (D : Chain A) (cap : ℕ) (k t : ℝ) : ℝ :=
  t ^ 2 / Real.log k * energy D cap

/-- The cloud scale accounts for all replicas exactly. -/
theorem scale {k : ℝ} (hk : 1 < k) (T t : ℝ) (l : ℕ) :
    raw k T t l = (t ^ 2 / Real.log k) * uSig k l T ^ 2 := by
  have hl := (Real.log_pos hk).ne'
  rw [raw, uSig, mul_pow T, uMac_sq hk.le]
  field_simp

variable (r : Registers) [Finite r.AB]
    {X : Type} [MetricSpace X] [OAI.NumberTheory.Transcendence.Schanuel.CAT.Space X]
    {v : Sites r.AB (2 * (r.s + 4)) → X}
    {k T t : ℝ} {l : ℕ}

/-- Raw anchor identity for the actual packet. The right side is
independent of the replica, marking and window after normalization. -/
theorem charged (hk : 1 < k) (h : Apartment v (raw k T t l)) (a : Test) :
    dist h.atlas.cold (h.atlas.ray (r.reference a)) ^ 2 =
      cost (r.reference a) (2 * (r.s + 4)) k t * uSig k l T ^ 2 := by
  rw [five r h, scale hk, cost]
  ring

/-- The same formula in signal units for arbitrary positive cap width. -/
theorem normalized (hk : 1 < k) (ht : 0 < T) (h : Apartment v (raw k T t l)) (a : Test) :
    (dist h.atlas.cold (h.atlas.ray (r.reference a)) / uSig k l T) ^ 2 =
      cost (r.reference a) (2 * (r.s + 4)) k t := by
  rw [div_pow, charged r hk h, mul_div_cancel_right₀ _ (pow_ne_zero 2 (uSig_pos hk _ ht).ne')]

end
end SectionConjecture.LogBound.RaySizes
