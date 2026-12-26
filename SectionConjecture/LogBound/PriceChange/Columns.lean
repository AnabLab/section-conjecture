import SectionConjecture.LogBound.PriceChange.PairedControl
import SectionConjecture.LogBound.PriceChange.Repetition

/-!
# Physical inputs of a single marking

Trmean 53–88 and trwindow 209–221, 314–355. Fix the sampled pages
and their trays before placing the digits. The two final gates are
chosen after these data.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance operandSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}

/-- Data on one marking before any choice of the digit charts. Both
preparations use the unpadded pages. The transport modes and amplifier
slots are taken out of the trays, with all their remaining slots passive. -/
structure Columns (p : Factors c) (z : UnitAddTorus (Fin d))
    (m m' : Menu) (R : Type) (q : ℕ) where
  src : Slot (LeafPlacement.layout m) → LeafColumns.Source c.F c.X
  θ : Circle → Spin
  sampled : p.x = LeafColumns.array (c := c) src θ z (tree (LeafPlacement.layout m)) p.t
  g : Slot (LeafPlacement.layout m') → c.Y.post ⇝ c.Y.post
  a : Slot (LeafPlacement.layout m') → Cell c.F.W c.Y.post
  scalar : p.a.toCell =
    ((tree (LeafPlacement.layout m')).value fun i => run (g i) (a i)) ⊠ cellO c.F.W p.q.reg.post
  y : R → Cell c.F.W (c.X.post ◇ c.Y.post)
  M : ThermalReg c.F.W.thermalScale
  Q : ThermalReg c.F.W.thermalScale
  H : ThermalReg c.F.W.thermalScale
  e : M ◇ H ⇝ p.q.reg.post
  origin : run e (cellO c.F.W M ⊠ cellO c.F.W H) = cellO c.F.W p.q.reg.post
  copies : p.t.reg.post = ampR (c.X.post ◇ M ◇ c.Y.post) q ◇ Q

namespace Columns

variable (j : Columns p z m m' R q)

/-- The two active pages with the Taylor modes in the middle. -/
abbrev X := c.X.post ◇ j.M ◇ c.Y.post

/-- Active pages and all their copies, in the order of the issued code. -/
abbrev register := j.X ◇ ampR j.X q

/-- Read the stationary scalar, reserving the modes for the last gate. -/
def scalarGate (i : Slot (LeafPlacement.layout m')) :
    j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post :=
  idG ⨷ j.g i

def scalarInput (i : Slot (LeafPlacement.layout m')) : Cell c.F.W (j.M ◇ c.Y.post) :=
  cellO c.F.W j.M ⊠ j.a i

def target (i : R) : Cell c.F.W j.X :=
  interpose j.M (j.y i)

/-- The old trays give a common spectator in this order. -/
def lay : j.register ◇ (j.Q ◇ j.H) ⇝ ((c.X ◇ c.Y) ◇ (c.join.tray p.t p.q).reg).post :=
  pairLayout (W := c.F.W) (X := c.X.post) (Y := j.M ◇ c.Y.post) j.copies
    (trays (A := c.X) (R := c.Y) c.join p.t p.q) (scalarOrder c.Y.post j.e)

omit [NeZero P] in
theorem stationary :
    p.a.toCell = run (scalarOrder c.Y.post j.e)
      (((tree (LeafPlacement.layout m')).value fun i =>
        run (j.scalarGate i) (j.scalarInput i)) ⊠ cellO c.F.W j.H) :=
  j.scalar.trans (scalarOrder_columns j.e j.origin _ j.g j.a).symm

variable {t C ζ : ℝ} {r : R → List ℝ}
    (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {S : ℝ} (A : ScanReading.Compiled c.F.W (beltP P c.w.m ◇ j.register)
      ((pairDesign fit F q hc K hz).pair.term S false)
      ((pairDesign fit F q hc K hz).pair.term S true))
    (T : Bool → j.register ⇝ j.register) (U : j.register ⇝ j.register)

local notation "B₀" => pairDesign fit F q hc K hz

/-- The terms on this marking, including the actual final gates. -/
def terms : Terms ((B₀).pair.term S false) ((B₀).pair.term S true) p :=
  pairedTerms fit F q hc K hz j.src j.θ j.sampled (scalarOrder c.Y.post j.e)
    j.copies j.scalarGate j.scalarInput j.stationary j.target A T U

open BoundaryCosts.Physical

/-- Exact placement on the installed chart. The final gate comparison
can use the same joint cell, without any new approximation. -/
theorem placed {e₀ V : ℝ} {m₀ : ℕ} (a : Installed c m₀ e₀ V)
    (W : SourceReference c) {t₀ : c.s.Tray} {q₀ : c.v.Tray}
    {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀)) (ht : W.t ≤ p.t) (hq : W.q ≤ p.q)
    (hy : F.value j.y = a.ref.toCell) :
    let u := j.terms fit F hc K hz A T U
    run u.j (u.y ⊠ u.s) = (W.extend (p := p) ht hq).toCell :=
  repeated_installed j.e j.origin a W hw ht hq (B₀) j.y hy j.copies

end Columns

end
end SectionConjecture.LogBound.PriceChange
