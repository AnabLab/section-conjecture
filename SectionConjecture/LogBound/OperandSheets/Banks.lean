import SectionConjecture.LogBound.OperandSheets.Windows

/-!
# The family of sheets at a single unstruck instruction

Proof-PrescribedRows §§3–4 and trchoice 351–360. Use the sheet
radii and count the actual rows. The budget is shared across all
markings and windows, including the H copy with no last actions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandSheets

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean FullRows OperandLetters InternalSheets
open scoped Classical

open PriceRows MarkedCatalogue CostedLists SignedSamples

variable {D : Design} {h o : ℕ}

/-- Data on the original alphabet of a marked instruction, before
choosing an order. The depth and phasing are per variable. -/
structure Banks (D : Design) (h o : ℕ) where
  L : Type
  [finite : Fintype L]
  K : Type
  [field : Field K]
  [number : NumberField K]
  e : L → ℕ+
  ι : K →+* qbar
  S : L → ℝ
  s : GrowthBudget K e
  slot : L ↪ Fin o
  wind : L → ℕ+
  shift : L → Circle
  X : Fin h → Type
  [ports : ∀ i, Fintype (X i)]
  B : ∀ i, Scored.Bank (X i)
  row : ∀ i, Window D (B i) L K

namespace Banks

attribute [local instance] finite field number ports

variable (A : Banks D h o) {k M : ℝ} {b j : ℕ} {E : Envelope}

/-- Omit both terminal gates without changing the bank or budget. -/
def internal : Banks D h o := { A with row := fun i => (A.row i).internal }

/-- Numerical requirements on the geometry and the original unstruck
program. No condition refers to the order of comparison. -/
structure Fits (hk : 2 ≤ k) (b j : ℕ) (M : ℝ) (E : Envelope) : Prop where
  pos : 0 < h
  depth : ∀ l, 0 < A.S l
  pit : tick b * (5 * A.s.pit A.S) ≤ signal k j * E.F
  letters : (D.pair.letters : ℝ) + 2 ≤ E.F
  margin : D.pair.scoreBound + M ≤ E.F
  heat : ∀ i, (A.B i).Heated (units hk b j) E.F
  size : ∃ d : ℝ, 8 * d + 2 ≤ E.F ∧ ∀ i, BankSize k b j d (A.X i)
  paid : ∀ i, (A.row i).Paid A.s

variable {A} {hk : 2 ≤ k}

theorem Fits.internal (a : A.Fits hk b j M E) : A.internal.Fits hk b j M E where
  pos := a.pos
  depth := a.depth
  pit := a.pit
  letters := a.letters
  margin := a.margin
  heat := a.heat
  size := a.size
  paid i := (A.row i).paid_internal A.s (a.paid i).motion

/-- Use both terms and both fills of the ordered pair at this exact signal. -/
def Fits.price (a : A.Fits hk b j M E) (dir : Bool) :
    GateBlock.AtPrice hk b j h o M E D.pair.rowCount :=
  GateBlock.AtPrice.of_pair D.pair hk a.pos dir A.ι A.S A.s A.slot A.wind A.shift
    A.B (fun i => (A.row i).sheet (signal k j) dir)
    a.depth a.pit a.letters a.size.choose_spec.1 a.margin a.heat a.size.choose_spec.2
    (fun _ => rfl) (fun _ => rfl) (fun i => (A.row i).paid_point _ _ _ (a.paid i))
    (fun i => (a.paid i).last dir) (fun i => (a.paid i).last (!dir))

theorem Fits.price_rows (a : A.Fits hk b j M E) (dir : Bool) (i : Fin h) :
    (a.price dir).block.rows i = ((A.row i).sheet (signal k j) dir).data := rfl

end Banks

end
end SectionConjecture.LogBound.OperandSheets
