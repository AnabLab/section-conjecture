import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Chart
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
# One step of a nested reading in the original space at infinity

Lemma 15.2 (`lem:source`). Start with the reference on the first factor
and a cold second factor. Shifting the first factor towards the hot end
adds at least twice the time times its restriction length to the reading.
Grading gives an inequality in the other direction on the graded point.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

open Arena

attribute [local instance] Arena.Facts.holds

variable {a : Arena} {X Q K R L : Type}

/-- Append a cold factor at level l, using the chart e. -/
def attach [Alphabet K] (e : X ≃ Q × K) (l : ℝ) (q : a Q) : a X :=
  run e.symm (q ⊠ a.anchor K l)

variable [Alphabet K]

/-- A change of coordinates recovers both factors. -/
theorem run_attach (e : X ≃ Q × K) (l : ℝ) (q : a Q) :
    run e (attach e l q) = q ⊠ a.anchor K l := by
  rw [attach, show e.symm = (invG e : _ ⇝ X) from rfl, run_inv']

/-- Equal cold temperatures regroup without loss. -/
theorem attach_cold [Alphabet X] [Alphabet Q] (a : Arena) (e : X ≃ Q × K) (l : ℝ) :
    attach e l (a.anchor Q l) = a.anchor X l := by
  rw [attach, ← a.anchor_prod, a.run_anchor]

/-- Appending an identical cold coordinate preserves squared distances. -/
theorem sq_attach (e : X ≃ Q × K) (l : ℝ) (q r : a Q) :
    dist (attach e l q) (attach e l r) ^ 2 = dist q r ^ 2 := by
  rw [attach, attach, dist_run, sq_pack, dist_self]
  ring

/-- Squared distance from cold minus squared distance from the point. -/
def gain [Alphabet X] (l : ℝ) (x y : a X) : ℝ :=
  dist (a.anchor X l) y ^ 2 - dist x y ^ 2

/-- Raw restriction length above the cold level, before division by
the common width and the logarithmic scale. -/
def excess (l : ℝ) (x : a X) : ℝ := a.length x - l * width X

variable [Alphabet X] [Alphabet Q]

/-- Distance to cold is unchanged by appending a cold factor. -/
theorem cold_attach (e : X ≃ Q × K) (l : ℝ) (q : a Q) :
    dist (a.anchor X l) (attach e l q) ^ 2 = dist (a.anchor Q l) q ^ 2 := by
  rw [← attach_cold a e, sq_attach]

/-- Full translation reads the excess length exactly. -/
theorem gain_shift (l : ℝ) (x y : a X) (s : ℝ) :
    gain l x (a.shift y s) = gain l x y + 2 * s * excess l x := by
  unfold gain excess
  rw [dist_comm _ (a.shift y s), a.dist_shift_sq, dist_comm x, a.dist_shift_sq,
    dist_comm y, dist_comm y, a.length_anchor]
  ring

/-- Lemma 15.2, an incremental estimate from the entropy of the
projection. The inner reference may already record several subgroups. -/
theorem gain_attach_shift (e : X ≃ Q × K) (l : ℝ) (x : a X) (q : a Q) {s : ℝ}
    (hs : 0 ≤ s) :
    gain l x (attach e l q) + 2 * s * excess l (gradeQ e x) ≤
      gain l x (attach e l (a.shift q s)) := by
  have h := dist_shift_left (run e x) q (a.anchor K l) hs
  rw [entropy_run] at h
  unfold gain excess
  rw [cold_attach, cold_attach, ← dist_run e x, ← dist_run e x, run_attach,
    run_attach, dist_comm _ (a.shift q s), a.dist_shift_sq, a.length_anchor,
    gradeQ_length, dist_comm q]
  linarith

/-- Reverse estimate by nonexpansive grading. The omitted kernel
term is a nonpositive contribution to the gain. -/
theorem gain_attach_grade (e : X ≃ Q × K) (l : ℝ) (x : a X) (q : a Q) :
    gain l x (attach e l q) ≤ gain l (gradeQ e x) q := by
  have h := dist_grade e x (attach e l q)
  rw [attach, gradeQ_pack] at h
  rw [gain, gain, cold_attach]
  exact sub_le_sub_left ((le_add_of_nonneg_right (sq_nonneg _)).trans h) _

/-- Extend a chart on the first factor to the full space, keeping
both colder coordinates together. Only the underlying sets enter. -/
def refineChart (e : X ≃ Q × K) (f : Q ≃ R × L) : X ≃ R × (L × K) :=
  (e.trans (Equiv.prodCongr f (Equiv.refl K))).trans (Equiv.prodAssoc R L K)

omit [Alphabet X] [Alphabet Q] in
/-- Extend the chart without changing a nested reference. -/
theorem attach_attach [Alphabet L] (e : X ≃ Q × K) (f : Q ≃ R × L)
    (l : ℝ) (q : a R) :
    attach e l (attach f l q) = attach (refineChart e f) l q := by
  apply run_injective (refineChart e f)
  rw [run_attach, a.anchor_prod]
  change run ((e : X ⇝ Q × K) ⨟ ((f : Q ⇝ R × L) ⨷ (idG : K ⇝ K)) ⨟
    (assocG : (R × L) × K ⇝ R × (L × K))) (attach e l (attach f l q)) = _
  rw [run_seq, run_attach, run_seq, run_par, run_id, run_attach, run_assoc]

omit [Alphabet K] [Alphabet X] [Alphabet Q] in
/-- Difference formula for separately translated templates. -/
theorem sq_shift (x y : a X) (s u : ℝ) :
    dist (a.shift x s) (a.shift y u) ^ 2 =
      dist x y ^ 2 + 2 * (s - u) * (a.length x - a.length y) + (s - u) ^ 2 * width X := by
  rw [← a.dist_shift_sq, ← a.dist_shift_shift (a.shift x (s - u)) y u,
    a.shift_shift, sub_add_cancel]

end
end SectionConjecture.LogBound.FlagMetric
