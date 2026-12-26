import SectionConjecture.LogBound.FullRows.ScalarForms
import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.MarkedCatalogue.FixedOffsets
import SectionConjecture.LogBound.SignedSamples.FixedLead

/-!
# Uniform scalar cost and stack size at the gate format

Lemma 22.2 and trchoice §23.1, item 4. Once the format bound F
is fixed, both the arithmetic scalar offset and the local charge
are paid by one list. There is no dependence on the variable
field, leaf shifts, replica, strike, cloud or number of markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PriceRows FullRows CostedLists PriceBounds Filter

namespace CostedLists.Envelope

/-- The same list is used over every coefficient field. -/
def pivots (E : Envelope) : Finset ℚ := (uniform_ratEntries ⌊E.F⌋₊).choose

theorem contains {α : Type} (E : Envelope) (u v : Schanuel.Pairing.Term α)
    (h : (Fintype.card (Cols u v) : ℝ) ≤ E.F) : ratEntries u v ⊆ E.pivots :=
  (uniform_ratEntries ⌊E.F⌋₊).choose_spec u v (Nat.le_floor h)

/-- Once the scalar and stack bounds are paid, only the two
fixed contributions from the physical gates remain. -/
def fixedCosts (E : Envelope) (moving other : ℝ) : SignedSamples.MarkedRows.Fixed :=
  ⟨E.pivots, ⌊E.F⌋₊, moving, other⟩

end CostedLists.Envelope

namespace SignedSamples

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {q M : ℝ} {E : Envelope}

namespace MarkedRows

attribute [local instance] fintype field number

variable {v : MarkedRows hk b j h q o}

/-- A single list for both signs, without any hypothesis on leaf data. -/
theorem rational_of_format (hf : v.N ≤ E.F) (i : Fin h) :
    ratEntries (v.rows i).u (v.rows i).v ⊆ E.pivots := by
  apply E.contains
  have h : (Fintype.card (Cols (v.rows i).u (v.rows i).v) : ℝ) + 2 ≤ v.N :=
    (v.bounded false i).cols
  linarith only [hf, h]

theorem offset_of_format (hf : v.N ≤ E.F) (hs : v.t = rowsScalarBudget v.e v.rows) :
    v.t.offset ≤ rationalOffset E.pivots := by
  rw [hs]
  exact rowsScalarBudget_offset_le v.e v.rows E.pivots (rational_of_format hf)

theorem local_of_format (p : Nat.Primes) (σ : v.K →+* ℂ_[p.val])
    (hf : v.N ≤ E.F) (hs : v.t = rowsScalarBudget v.e v.rows) :
    v.t.b p σ ≤ localCost p E.pivots :=
  local_scalar σ hs (rational_of_format hf)

/-- One cloud threshold pays the local scalar part of every such block,
including a change of coefficient field and of the request embedding. -/
theorem eventually_local (p : Nat.Primes) (E : Envelope) (C : ℝ) (hk : 2 ≤ κ) :
    ∀ᶠ b in atTop, ∀ j h q o, ∀ v : MarkedRows hk b j h q o,
      v.N ≤ E.F → v.t = rowsScalarBudget v.e v.rows → ∀ σ : v.K →+* ℂ_[p.val],
        tick b * (2 * v.t.b p σ + 5 * C) ≤ κ⁻¹ * signal κ j := by
  filter_upwards [eventually_cheap p E.pivots C hk] with b hb j h q o v hf hs σ
  refine le_trans ?_ (hb j)
  have ht := tick_pos b
  gcongr
  exact local_of_format p σ hf hs

end MarkedRows

namespace GateBlock

attribute [local instance] fintype field number

variable (g : GateBlock hk b j h o M) (hf : g.N ≤ E.F)

/-- The bound on the number of columns also bounds the number
of stacked row blocks. -/
theorem stack (hf : g.N ≤ E.F) (i : Fin h) :
    Fintype.card (Rows (g.rows i).u (g.rows i).v) ≤ ⌊E.F⌋₊ := by
  have hh := (g.bound i).cols
  have hc : (Fintype.card (Cols (g.rows i).u (g.rows i).v) : ℝ) ≤ E.F := by
    linarith only [hf, hh]
  simp only [Cols, Fintype.card_sum, Pivot.Branch.card_leaves] at hc
  exact card_rows.trans (Nat.le_floor hc)

/-- Use the common stack bound already at the unsigned gates. -/
def capped (hf : g.N ≤ E.F) : GateBlock hk b j h o M :=
  { g with R := ⌊E.F⌋₊
           bound := fun i => { g.bound i with rows := g.stack hf i } }

end GateBlock
end SignedSamples
end
end SectionConjecture.LogBound
