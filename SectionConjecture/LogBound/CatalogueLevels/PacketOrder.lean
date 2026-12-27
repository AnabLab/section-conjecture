import SectionConjecture.LogBound.CatalogueLevels.CopiedAddress

/-!
# The marking and window coordinates before any cast

Trchoice 371–425. Order the arithmetic program solely by the
dimensions of the issued table. Its marking coordinate is transported
to the marked fibre at the chosen refinement. On the event of stable
lengths both projections agree with those used on the physical board.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

local notation "A" => Request h d × Test

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {p₀ : Plant a.c w (Book.accuracy (allowance σ B / 4 / 2) (5 * Request.count h d)) (Γ i) n}

open MeasuredFlags

variable (R : Readings a p₀ e X (allowance σ B)) (m : ℕ) {Y : Type} [Fintype Y]
  (alt : Request h d → Y) (len : ℕ → Request h d → Y → ℕ)

variable {m alt len}
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)

variable (b : Charts (p₀ := p₀) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)

variable (tbl : PriceRows.ProgramTerms h d Y)
  (P : ℕ → Y → ℕ)
  (size : ∀ l ν y, len l ν y = (tbl.marks m ν y : ℕ) * P l y)
  (marks : ∀ c : Request h d × Test, (tbl.marks m c.1 (alt c.1) : ℕ) = count (Γ i) n c)

local notation "raw" => (fun l => sel (u.index l))

/-- Number the rows by the original table before the phase, board
and cast are chosen. The final window coordinate varies fastest. -/
def packetOrder {L B C W : ℕ} (size : L = B * W) (marks : B = C) :
    Fin L ≃ Fin C × Fin W :=
  ((finCongr size).trans finProdFinEquiv.symm).trans
    ((finCongr marks).prodCongr (Equiv.refl _))

omit [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] [Fintype Y] in
/-- The three order identities needed by `Installation.replica_banks`.
The only change of numbering at the stable length is the transport
by the observed equality of lengths. -/
theorem Positions.packet_order (l : ℕ) (stable : len (raw l) = s.L)
    (c : Request h d × Test) :
    let order := packetOrder (size (raw l) c.1 (alt c.1)) (marks c)
    let perm := finCongr (congrFun (congrFun stable c.1) (alt c.1))
    (a.priceBoard (s.V c) m).board.P = P (raw l) (alt c.1) ∧
      (∀ f, (s.order c (perm f)).1 = (order f).1) ∧
      (∀ f, (s.order c (perm f)).2.val = (order f).2.val) := by
  have hw : (a.priceBoard (s.V c) m).board.P = P (raw l) (alt c.1) := by
    apply Nat.mul_left_cancel (tbl.marks m c.1 (alt c.1)).pos
    rw [← size, stable, marks c, s.size c]
  refine ⟨hw, ?_, ?_⟩
  · intro f
    apply Fin.ext
    change f.val / (a.priceBoard (s.V c) m).board.P = f.val / P (raw l) (alt c.1)
    rw [hw]
  · intro f
    change f.val % (a.priceBoard (s.V c) m).board.P = f.val % P (raw l) (alt c.1)
    rw [hw]

end
end SectionConjecture.LogBound.Plant.Readings
