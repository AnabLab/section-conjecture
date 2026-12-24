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
