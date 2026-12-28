import SectionConjecture.LogBound.InternalSheets.PhysicalAngles
import SectionConjecture.LogBound.TraceCharts.SampledGate

/-!
# Shared samples across marked blocks

Trmean 217–250 and 316–323. At a fixed outer observation, the
sampling coordinate and the cusp coordinate agree across the two
rows, independently of the label and of the perturbation angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows TraceCharts
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters}
  (s : Slots c g) (o : s.Outer b) {I : Type}
  (m m' : MarkedRows hk b j n q (c.ordinary + c.privateDim))

/-- Both rows read the same variable outside the perturbation slots. -/
def SharedSlot (i : m.L) (i' : m'.L) : Prop :=
  (∀ d : Fin g, m.slot i ≠ finSumFinEquiv (.inl (s.order (.inr d)))) ∧
  m.slot i = m'.slot i' ∧ m.wind i = m'.wind i' ∧ m.shift i = m'.shift i' ∧
  m.e i = m'.e i' ∧ m.S i = m'.S i'

variable {s m m'} {i : m.L} {i' : m'.L}

/-- One shared slot gives identical tints even when the labels and
the inner angular observation both differ. -/
theorem SharedSlot.tint_eq (h : SharedSlot s m m' i i') (a a' : I)
    (t t' : UnitAddTorus (Fin g)) :
    tint m.e m.S (palette m (s.recover b (o, a, t))).2 i =
      tint m'.e m'.S (palette m' (s.recover b (o, a', t'))).2 i' := by
  obtain ⟨havoid, hslot, hw, hd, he, hS⟩ := h
  have heq := tint_recover_eq s o t' a' a' m m' (fun _ : Unit => i) (fun _ => i')
    (fun _ => hslot) (fun _ => hw) (fun _ => hd) (fun _ => he) (fun _ => hS)
  refine Eq.trans ?_ (congrFun heq ())
  simp only [tint, Function.comp_apply, palette_recover_eq_of_avoids s o m i havoid a a' t t']

open SampleDisc

/-- Rotating the sigma sample preserves agreement of both arguments.
The branch multiplier is applied separately at the cusp. -/
theorem angles_tint_eq {Λ Λ' : Type} [DecidableEq Λ] [DecidableEq Λ']
    {e : Λ → ℕ+} {e' : Λ' → ℕ+} {S : Λ → ℝ} {S' : Λ' → ℝ}
    {θ : Λ → Circle} {θ' : Λ' → Circle} {js jc : Λ} {js' jc' : Λ'}
    (h : js ≠ jc) (h' : js' ≠ jc') (hσ : tint e S θ js = tint e' S' θ' js')
    (hκ : tint e S θ jc = tint e' S' θ' jc') {N : ℕ} (l : Fin N) :
    tint e S (angles js l θ) js = tint e' S' (angles js' l θ') js' ∧
    tint e S (angles js l θ) jc = tint e' S' (angles js' l θ') jc' := by
  constructor
  · simp only [angles, tint, Circle.coe_mul, ← mul_assoc]
    exact congrArg (· * _) hσ
  · simpa only [angles, tint, ite_eq_right h.symm, ite_eq_right h'.symm, mul_one] using hκ

end SectionConjecture.LogBound.InternalSheets
