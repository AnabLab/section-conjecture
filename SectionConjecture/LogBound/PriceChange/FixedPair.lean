import SectionConjecture.LogBound.PriceChange.FixedMotion
import SectionConjecture.LogBound.PriceChange.FixedLast
import SectionConjecture.LogBound.PriceChange.PairedUnits

/-!
# The full arithmetic row at a prescribed window

Trwindow 209–221 and trmean 53–88. Pair the two inputs in the
common field and pad the terminal unit on the same arithmetic
register. The physical reading uses exactly this row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open VolumeComparison Puiseux Groups FullRows LeafLinks
open scoped Classical

namespace FixedPorts

variable {δ : Type} (X Z Y : Reg δ) (P : ℕ) [NeZero P] (m : δ → ℕ) [∀ i, NeZero (m i)]
    (D : OperandLetters.Design)
    (A : ∀ l, Fin (D.g l) → Reg δ) (cf : ∀ l j i, GHZ.Config (A l j i))
    (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ j, A l j i)
    (i : δ) (pp : Fin P) (t ε : ℝ)
    {I F J L H B : Type} [Fintype I] [Field F] [Fintype J] [Field L] [NumberField L]
    [Fintype H] [Field B] (js jc : I) (φ : F →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : D.I → Air I F (X i)) (h : D.I → Air H B (Y i))
    (u : Air J L (Z i × Y i))

local notation "pages" => X.prod (Z.prod Y)

/-- The bank and its row at the indicated day and window. The two
inputs may share variables, in particular the cusp coordinate. -/
def paired : Packed D J L :=
  let p : Padded (pages) i (P * m i) :=
    ⟨pad (pages) D.q, (bank (pages) P m t ε D.q i).W.gen.portLayout,
      leg (pages) P m t ε D.q i⟩
  pack (window (pages) P m D A cf π i pp t ε
    (fun l => motion X Z Y i (P * m i) (Equiv.refl _) js jc φ χ ψ ξ ι (g l) (h l) p)
    (last X Z Y i (P * m i) u p))

end FixedPorts

namespace Columns.Charts

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance fixedPairSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {R : Type} {m m' : Menu} {q : ℕ}
    {j : Columns p z m m' R q} {t C ζ : ℝ} {r : R → List ℝ}
    {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {K : ℝ} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S) (i : c.ι)
    {I A J L H B : Type} [Fintype I] [Field A] [Fintype J] [Field L] [NumberField L]
    [Fintype H] [Field B]
    (js jc : I) (φ : A →+* qbar) (χ : B →+* qbar)
    (ψ : I ↪ J) (ξ : H ↪ J) (ι : L →+* qbar)
    (g : Slot (LeafPlacement.layout m) → Air I A (c.X i))
    (h : Slot (LeafPlacement.layout m') → Air H B (c.Y i))
    (u : Air J L ((j.M ◇ c.Y.post) i))

variable {ε : ℝ} (hε : c.F.W.eps i = ε) (pp : Fin P)

local notation "B₀" => pairDesign fit F q hc K hz

set_option maxHeartbeats 400000 in
include hε in
omit [Fintype I] [Fintype H] in
/-- Both units descend in the assigned field and both cuts keep the
assigned numbering. All choices on the right are arithmetic. -/
theorem fixed_pair :
    FixedPorts.pack ((v.pairedUnits hS i (Equiv.refl _) js jc φ χ ψ ξ ι g h u).row pp) =
      FixedPorts.paired c.X.toReg j.M.toReg c.Y.toReg P c.w.m (B₀)
        (fun l j => (v.D l j).toReg) v.cf v.π i pp t ε js jc φ χ ψ ξ ι
        (fun l => g l.1) (fun l => h l.2) u := by
  change FixedPorts.pack (v.physicalWindow hS i pp
    (v.panelMotion hS i (Equiv.refl _) js jc φ χ ψ ξ ι g h) (v.panelLast hS i u)) = _
  rw [funext (v.fixed_motion hS i (Equiv.refl _) js jc φ χ ψ ξ ι g h hε),
    funext (v.fixed_last hS i u hε)]
  exact fixed_window hS i v hε pp _ _

end Columns.Charts
end
end SectionConjecture.LogBound.PriceChange
