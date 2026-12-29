import SectionConjecture.LogBound.SeedEstimates.ScalarBills
import SectionConjecture.LogBound.JointPlan.Centres.ActiveRegister

/-!
# Scalar columns on the issued arithmetic band

Trmark 58–64, trcal 114–138. Keep the columns of both copies of the
shared register and the extra columns in the original order. The
specialization of a grade and the markings of individual blocks can
vary while the format, the band and the scalar invoice stay fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan
open scoped Grid Alphabet

/-- An ordered decomposition of the full scalar register. A repeated
summand has its own index, even if its columns have the same type. -/
structure ScalarColumns (Z : Systems) where
  B : Type
  [finite : Fintype B]
  I : B → FI
  order : (Σ b, (I b).α) ≃ (ActiveRegister.scalar Z).α

attribute [instance] ScalarColumns.finite

namespace ScalarColumns

variable {A : Type} [Finite A] {Z : A → Systems} (s : ∀ a, ScalarColumns (Z a))

/-- Use exactly the ordered summands in the page and the invoice. -/
abbrev formats : ScalarFormats where
  Z := A
  page a := ⟨(s a).B, fun b => ((s a).I b).α⟩
  B a := (s a).B
  ι a b := ((s a).I b).α
  temp _ := GridInputs.cap

/-- Round at the packet's own scale. -/
theorem length (b : CentralBand) {k : ℕ} (hk : 2 ≤ k) :
    ((b.cuts k).len : ℝ) ≤ b.width / Real.log 2 * Real.log k := by
  have hn : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h := ScalarCopy.Fits.rounded (J := b.cuts k)
    (x := -(b.span * Real.log k)) (y := b.span * Real.log k) rfl rfl
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  unfold CentralBand.width
  linarith [Real.log_le_log (by norm_num) hn]

variable (a : A) {R : (formats s).B a → ℕ → Type}
    {v : TourFormats} {h d : ℕ} {w : Scales.Band} {δ Bc : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {b : CentralBand}
    {res : v.Reservation h d w hδ hB (b.width / Real.log 2)}

/-- Place the actual blocks on the displayed band. The wiring of the page
is the one used on the scalar side of the character regrouping. -/
theorem on_band (paid : TourFormats.ScalarBills res (formats s))
    {k : ℕ} (hk : 2 ≤ k) (empty : ∀ i, Nonempty (R i 0))
    (u : ∀ i, SamplePages.Block ((formats s).ι a) R (((s a).I i).α) (b.cuts k)) :
    ∃ p : Plan R res.count,
      let m := SamplePages.page (b.cuts k) (ActiveRegister.scalar (Z a)) (s a).order u
      Ready (k : ℝ) m p ∧
        ((paid.bill a).invoice.order k m p).recipe = (paid.bill a).invoice.recipe ∧
        width ((Band.regionWire (b.cuts k) (ActiveRegister.scalar (Z a))).X ×
          ((paid.bill a).invoice.order k m p).W) ≤
          (paid.bill a).invoice.budget * Real.log k := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from le_trans (by decide) hk)
  obtain ⟨p, hp⟩ := paid.seats a k hk' (K := fun _ => b.cuts k)
    (fun _ => length b hk) empty u
  let e := SamplePages.layout (b.cuts k) (ActiveRegister.scalar (Z a)) (s a).order
  obtain ⟨good, hw⟩ := hp ((Pattern.quotient (GoodChart.allQ (X :=
    (Band.regionWire (b.cuts k) (ActiveRegister.scalar (Z a))).X))).pre e)
  exact ⟨p, good, hw (paid.bill a)⟩

end ScalarColumns
end
end SectionConjecture.LogBound.SeedEstimates
