import SectionConjecture.LogBound.CatalogueLevels.IssuedCharts

/-!
# Reading the issued address through the copies

Proof-PrescribedRows §§3 and 8. At each raw sample on the stable
event the first coordinate in the packet is an ordinal in the
original table of marks. Read that ordinal and the original
window through the actual padding, before receiver matching.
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
local notation "pad" => (fun ν => WindowCopies.common (s.positive ν) (alt ν))

omit [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] [Fintype Y] in
include size in
/-- Stable lengths pin the entire vector of raw window counts at
once. Division uses the multiplicity of the particular alternative,
even if it has the same price as some other alternative. -/
theorem Positions.all_windows :
    ∀ᶠ l in u.cloud, ∀ ν y,
      P (raw l) y = s.L ν y / (tbl.marks m ν y : ℕ) := by
  filter_upwards [s.stable] with l hl
  intro ν y
  rw [← hl, size, Nat.mul_div_cancel_left _ (tbl.marks m ν y).pos]

omit [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)] [Fintype Y] in
include size marks in
/-- With the preselected multiplicities, every issued window
at the chosen alternative is a window of the physical board. -/
theorem Positions.windows :
    ∀ᶠ l in u.cloud, ∀ c : Request h d × Test,
      P (raw l) (alt c.1) = (a.priceBoard (s.V c) m).board.P := by
  filter_upwards [s.all_windows tbl P size] with l hl
  intro c
  rw [hl, s.size c, ← marks c, Nat.mul_div_cancel_left _ (tbl.marks m c.1 (alt c.1)).pos]

variable {Z : Type}
  (initial : ∀ c : Request h d × Test, (tbl.marks 0 c.1 (alt c.1) : ℕ) = count (Γ i) n c)
  (tag : ∀ ν y, Test → Fin (tbl.marks 0 ν y) → Z)
  (installed : ∀ c : Request h d × Test, Γ i → Fin (n c.1 c.2) → Z)
  (htag : ∀ c : Request h d × Test, ∀ x b₀,
    installed c x b₀ = tag c.1 (alt c.1) c.2
      (((finCongr (initial c)).trans (entry (Γ i) n c)).symm (x, b₀)))

include size marks htag in
/-- Read back the original ordinal at replica zero from the real
pair of the packet. The only condition on the sample is the same
table equality as in `Positions.stable`. It is independent of the
cast, phases, embeddings, and choice of any successful cell. -/
theorem Positions.copied_address (l : ℕ) (stable : len (raw l) = s.L)
    (c : Request h d × Test) :
    ∃ hl : s.L c.1 (alt c.1) = (tbl.marks m c.1 (alt c.1) : ℕ) * P (raw l) (alt c.1),
      ∀ j : Fin (WindowCopies.length (s.L c.1)),
        let x := (copied R s b φ c).order j
        let z := copiedSlot R s b φ c x.1
        let r := finProdFinEquiv.symm (finCongr hl ((pad c.1).index j))
        installed c z.1 z.2 = tag c.1 (alt c.1) c.2
          (finCongr ((marks c).trans (initial c).symm) r.1) ∧ x.2.val = r.2.val := by
  have hl : s.L c.1 (alt c.1) = (tbl.marks m c.1 (alt c.1) : ℕ) * P (raw l) (alt c.1) := by
    rw [← stable, size]
  have hw : P (raw l) (alt c.1) = (a.priceBoard (s.V c) m).board.P := by
    apply Nat.mul_left_cancel (tbl.marks m c.1 (alt c.1)).pos
    rw [← hl, marks c, s.size c]
  refine ⟨hl, fun j => ?_⟩
  let v := (pad c.1).index j
  let r := finProdFinEquiv.symm (finCongr hl v)
  have hm : (s.order c v).1 = finCongr (marks c) r.1 := by
    apply Fin.ext
    change v.val / (a.priceBoard (s.V c) m).board.P = v.val / P (raw l) (alt c.1)
    rw [hw]
  constructor
  · rw [copiedSlot_order]
    change installed c (entry (Γ i) n c (s.order c v).1).1
      (entry (Γ i) n c (s.order c v).1).2 = _
    rw [hm, htag c]
    apply congrArg (tag c.1 (alt c.1) c.2)
    change (finCongr (initial c)).symm
      ((entry (Γ i) n c).symm (entry (Γ i) n c (finCongr (marks c) r.1))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change v.val % (a.priceBoard (s.V c) m).board.P = v.val % P (raw l) (alt c.1)
    rw [hw]

end
end SectionConjecture.LogBound.Plant.Readings
