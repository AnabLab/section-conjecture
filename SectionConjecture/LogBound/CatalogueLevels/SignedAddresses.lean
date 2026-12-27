import SectionConjecture.LogBound.CatalogueLevels.CopiedAddress
import SectionConjecture.LogBound.CatalogueLevels.WindowReading

/-!
# Issued addresses of the original signed windows

Proof-PrescribedRows §§3 and 8. Follow the actual arithmetic source
order and both copy orders to the marking at replica zero. The last
motion at the receiver never changes this choice.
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

variable {Z : Type}
  (initial : ∀ c : Request h d × Test, (tbl.marks 0 c.1 (alt c.1) : ℕ) = count (Γ i) n c)
  (tag : ∀ ν y, Test → Fin (tbl.marks 0 ν y) → Z)
  (installed : ∀ c : Request h d × Test, Γ i → Fin (n c.1 c.2) → Z)
  (htag : ∀ c : Request h d × Test, ∀ x b₀,
    installed c x b₀ = tag c.1 (alt c.1) c.2
      (((finCongr (initial c)).trans (entry (Γ i) n c)).symm (x, b₀)))

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights UnitGrid Realization

variable [HasFullValueGroup] {j : ℕ} {r : Reports v} {P₀ : ℕ → Flags.Presentation}
  {t : ℝ} {receivers : Lists p h d u.cloud (u.ok m)}
  {v₀ : ∀ l ν, Torus p (receivers.dim l ν)} {ν : Request h d}
  {pairs : ∀ j₁, Pair r.book sel u m j j₁ (WindowCopies.length (s.L ν)) σ}
  (W : WindowReading (r := r) R s b φ P₀ t receivers v₀ ν pairs)

include size marks htag in
/-- The lift used in the full probe, the tag invoiced before
the first replica and the arithmetic window all come from this slot. -/
theorem WindowReading.issued_address (l : ℕ) (stable : len (raw l) = s.L) (z : Test) :
    ∃ hl : s.L ν (alt ν) = (tbl.marks m ν (alt ν) : ℕ) * P (raw l) (alt ν),
      ∀ j : Fin (WindowCopies.length (s.L ν)),
        let k := (W.src z).e (W.copy.index j)
        let x := (copied R s b φ (ν, z)).order (slotOrder s (ν, z) (W.src z).e W.copy j)
        let y := (W.src z).order (W.copy.index j)
        let v := entry (Γ i) n (ν, z) y.1
        let p := finProdFinEquiv.symm (finCongr hl k)
        (copiedSlot R s b φ (ν, z) x.1).1 = (W.src z).index (W.copy.index j) ∧
        installed (ν, z) v.1 v.2 = tag ν (alt ν) z
          (finCongr ((marks (ν, z)).trans (initial (ν, z)).symm) p.1) ∧ y.2.val = p.2.val := by
  obtain ⟨hl, h⟩ := Positions.copied_address R s b φ tbl P size marks initial tag installed htag
    l stable (ν, z)
  refine ⟨hl, fun j => ⟨W.slot_lift R s b φ z j, ?_⟩⟩
  have read := h (slotOrder s (ν, z) (W.src z).e W.copy j)
  dsimp only at read ⊢
  have idx := W.copy.index_matching (pad ν) (W.src z).e j
  have pos := W.slot R s b φ z j
  dsimp only at pos
  rw [show (pad ν).index (slotOrder s (ν, z) (W.src z).e W.copy j) = _ from idx] at read
  exact ⟨(congrArg (fun y => installed (ν, z) y.1.1 y.1.2) pos.symm).trans read.1,
    (congrArg (fun y => y.2.val) pos.symm).trans read.2⟩

end
end SectionConjecture.LogBound.Plant.Readings
