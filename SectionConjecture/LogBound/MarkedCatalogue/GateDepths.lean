import SectionConjecture.LogBound.MarkedCatalogue.PhysicalPrices

/-!
# Charging the two depths of the unsigned gates

Trchoice 165–206 and Proof-PrescribedRows §§5–6. Supply the slope
and offset estimates before the order, score and sign are installed.
The normalization is the one paid on the packet. The order bounds
and fixed charges are common to the common and the lead calculation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples.GateBlock

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation PriceRows FullRows CostedLists PriceBounds Scales MarkedCatalogue

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o m : ℕ} {M : ℝ}
  (v : GateBlock hk b j h o M) {E : Envelope} {B : Band}
  {a s g H C₁ C₂ A W x : ℝ}
  {c : Cutoffs κ (Flags.Amplitude.dyadic m) b j}
  {u w : GrowthBudget v.K v.e}

/-- Bounds on the constant terms of the two parts of the raw
growth budget. They precede multiplication by the window count. -/
structure Offsets (H g C₁ C₂ : ℝ) (c : Cutoffs κ (Flags.Amplitude.dyadic m) b j)
    (u w : GrowthBudget v.K v.e) : Prop where
  count : (Fintype.card v.L : ℝ) ≤ v.N
  budget : v.s = u.merge w
  moving : u.offset ≤ C₁
  remaining : w.offset ≤ C₂ + g * (2 ^ c.moving * H + Real.log (2 * 2 ^ c.moving)) +
    g * ((1 + 2 ^ c.taylor) * κ)

variable {v}

theorem Offsets.estimates (l : v.Offsets H g C₁ C₂ c u w)
    (hf : v.N ≤ E.F) (hx : |x| ≤ M)
    (hw : normalization A W ≤ E.F * (κ / κ ^ s) ^ 2)
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hl : 5 * g ≤ E.C * (1 + Real.log κ) ^ E.degree) :
    ((v.capped hf).marked A W hx).Estimates E H s g C₁ C₂ c u w :=
  ⟨hm, l.count, hf, hw, le_rfl, rfl, l.budget, hg, hl, l.moving, l.remaining⟩

variable (v)

/-- The ordinary depths apply to the four common tests and also to
the internal comparison in H. -/
def Ordinary (H s g C₁ C₂ : ℝ) (c : Cutoffs κ (Flags.Amplitude.dyadic m) b j) : Prop :=
  ∃ (u w : GrowthBudget v.K v.e) (d : v.L → ℝ), v.Offsets H g C₁ C₂ c u w ∧
    (∀ i, 1 ≤ d i) ∧
    (∀ i, u.slope i + w.slope i ≤ d i * (g * H)) ∧
    (∀ i, d i * κ ^ s ≤ 5 * g * v.S i)

/-- The lead comparison uses the receiver depth at the time
variables. Only the other variables pay the ramp. -/
def Lead (B : Band) (a s g C₁ C₂ : ℝ) (c : Cutoffs κ (Flags.Amplitude.dyadic m) b j) : Prop :=
  ∃ (u w : GrowthBudget v.K v.e) (d : v.L → ℝ) (time : Set v.L),
    v.Offsets (ordinary B κ) g C₁ C₂ c u w ∧ (∀ i, 1 ≤ d i) ∧
    (∀ i ∉ time, u.slope i + w.slope i ≤ d i * (g * (ordinary B κ + ramp B κ))) ∧
    (∀ i ∉ time, d i * κ ^ s ≤ 5 * g * v.S i) ∧
    (∀ i ∈ time, u.slope i + w.slope i ≤ d i * g) ∧
    (∀ i ∈ time, d i * κ ^ a ≤ 5 * g * v.S i)

variable {v}

theorem Ordinary.budget (l : v.Ordinary H s g C₁ C₂ c)
    (hf : v.N ≤ E.F) (hx : |x| ≤ M)
    (hw : normalization A W ≤ E.F * (κ / κ ^ s) ^ 2)
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hl : 5 * g ≤ E.C * (1 + Real.log κ) ^ E.degree)
    (hH : 1 ≤ H) :
    ((v.capped hf).marked A W hx).CommonBudget E (E.fixedCosts C₁ C₂).offset
      H (κ⁻¹ + H / κ ^ s) s := by
  obtain ⟨u, w, d, h, hd, hs, ht⟩ := l
  exact (h.estimates hf hx hw hm hg hl).common hH hd hs ht

theorem Lead.budget (l : v.Lead B a s g C₁ C₂ c)
    (hf : v.N ≤ E.F) (hx : |x| ≤ M)
    (hw : normalization A W ≤ E.F * (κ / κ ^ s) ^ 2)
    (hm : 2 ≤ m) (hg : 1 ≤ g) (hl : 5 * g ≤ E.C * (1 + Real.log κ) ^ E.degree) :
    ((v.capped hf).marked A W hx).CommonBudget E (E.fixedCosts C₁ C₂).offset
      (ordinary B κ) (RowCost.arch B κ a s) s := by
  obtain ⟨u, w, d, time, h, hd, hs, ht, hs', ht'⟩ := l
  exact (h.estimates hf hx hw hm hg hl).arc time hd hs ht hs' ht'

/-- A gate block carrying the prescribed count at every marked
window. The number of variables can depend on the label. -/
structure AtPrice (hk : 2 ≤ κ) (b j h o : ℕ) (M : ℝ) (E : Envelope) (R : ℕ) where
  block : GateBlock hk b j h o M
  size : block.N ≤ E.F
  exact : ∀ i, Fintype.card (Rows (block.rows i).u (block.rows i).v) = R

namespace AtPrice

variable {R : ℕ} (v : AtPrice hk b j h o M E R)

def gates : GateBlock hk b j h o M := v.block.capped v.size

theorem weight (i : Fin h) (P : ℕ) :
    Output.Family.weight (v.gates.rows i).u (v.gates.rows i).v P = ((R * P : ℕ) : ℝ) := by
  rw [Nat.cast_mul]
  exact congrArg (fun r : ℕ => (r : ℝ) * P) (v.exact i)

end AtPrice
end
end SectionConjecture.LogBound.SignedSamples.GateBlock
