import SectionConjecture.LogBound.LeafLinks.ScalarOrder

/-!
# The installed reference with the scalar transport modes

Trcal 153–189 and 449–478. Swap the fresh modes back into the
extended tray after placing the two active pages.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open scoped Classical

local instance : InterpolationSystem := recovery.sky


open SurfaceEnergy.JetCost Construction JointPlan Flags
open ProductDisks BoundaryCosts.Physical

variable {w : Regime} {k ε A : ℝ} {P d m n : ℕ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {Q M H : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR (c.X.post ◇ M ◇ c.Y.post) n ◇ Q)
    (e : M ◇ H ⇝ p.q.reg.post)
    (he : run e (cellO c.F.W M ⊠ cellO c.F.W H) = cellO c.F.W p.q.reg.post)

local notation "joint" => c.X.post ◇ M ◇ c.Y.post
local notation "placed" => pairLayout (W := c.F.W) (X := c.X.post) (Y := M ◇ c.Y.post)
  hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) (scalarOrder c.Y.post e)

set_option maxHeartbeats 400000 in
include he in
/-- Exact placement of the entire reference even when the modes
used for the scalar transport are included in the active register. -/
theorem scalarOrder_place (x : Hall c.F.C (c.X ◇ c.Y)) :
    run (placed) ((interpose M x.toCell ⊠ amp (cellO c.F.W (joint)) n) ⊠
      (cellO c.F.W Q ⊠ cellO c.F.W H)) =
      (x ⊠ hallO c.F.C (c.join.tray p.t p.q).reg).toCell := by
  have h := pair_reference (W := c.F.W) (X := c.X.post) (Y := M ◇ c.Y.post)
    hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) (scalarOrder c.Y.post e)
    (interpose M x.toCell) (cellO c.F.W H)
  rw [scalarOrder_weave (W := c.F.W) (X := c.X.post) (Y := c.Y.post)
    e x.toCell (cellO c.F.W p.t.reg.post) (cellO c.F.W H), he] at h
  refine h.trans ?_
  rw [Zone.toCell_pack, Zone.toCell_hallO]
  refine (weave_twice (X := c.X.post) (Y := c.Y.post)
    (x.toCell ⊠ (cellO c.F.W p.t.reg.post ⊠ cellO c.F.W p.q.reg.post))).trans ?_
  exact congrArg (fun z => x.toCell ⊠ z)
    ((HasCellAction.wired c.F.W).base_pair p.t.reg.post p.q.reg.post).symm

include he in
/-- Extend both trays from the installed chart to the terminal gates. -/
theorem scalarOrder_installed (a : Installed c m ε A)
    (W : SourceReference c) {t₀ : c.s.Tray} {q₀ : c.v.Tray}
    {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀)) (ht : W.t ≤ p.t) (hq : W.q ≤ p.q) :
    run (placed) ((interpose M a.ref.toCell ⊠ amp (cellO c.F.W (joint)) n) ⊠
      (cellO c.F.W Q ⊠ cellO c.F.W H)) =
      (W.extend (p := p) ht hq).toCell := by
  rw [SourceReference.extend, hw, Installed.padded, thru_origin, thru_origin]
  exact scalarOrder_place hd e he a.ref

end
end SectionConjecture.LogBound.LeafLinks
