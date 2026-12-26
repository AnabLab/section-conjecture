import SectionConjecture.LogBound.LeafLinks.PairOrder
import SectionConjecture.LogBound.BoundaryCosts.PhysicalCalibration

/-!
# Placement of the installed joint reference

Trcal 153–189. The reference occupies both active pages. All new
slots are at the origin, including the copies of the active register.
Enlarging the old trays then agrees exactly with the order used for
the arithmetic array.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open ProductDisks FinitePanels PassiveWindows BoundaryCosts.Physical

local instance placementSky : InterpolationSystem := recovery.sky

/-- Enlarging a tray of origins leaves the point on the old pages intact. -/
theorem thru_origin {ι : Type} {F : Pod ι} {r : Pitch F} {s : r.Stock}
    {X : Safe F.C.mood} {t u : s.Tray} (h : t ≤ u) (x : Hall F.C X) :
    thru h (x ⊠ hallO F.C t.reg) = x ⊠ hallO F.C u.reg := by
  apply (Whole.iso_place F.C r.l u).injective
  refine (place_thru (s := s) h (x ⊠ hallO F.C t.reg)).trans ?_
  exact (Whole.place_pack_o F.C r.l t x).trans (Whole.place_pack_o F.C r.l u x).symm

private theorem weave_twice {ι : Type} {W : Env ι} {X Y D H : ThermalReg W.thermalScale}
    (x : Cell W ((X ◇ Y) ◇ D ◇ H)) : run weaveG (run weaveG x) = x := by
  unfold weaveG wakeG
  circuit

variable {w : Regime} {k ε D : ℝ} {P d m n : ℕ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR (c.X.post ◇ c.Y.post) n ◇ Q)

local notation "joint" => c.X.post ◇ c.Y.post
local notation "trays₀" => trays (A := c.X) (R := c.Y) c.join p.t p.q
local notation "layout₀" => pairLayout hd (trays₀)
  (idG : c.Y.post ◇ p.q.reg.post ⇝ c.Y.post ◇ p.q.reg.post)

/-- The two interleavings cancel for any joint point. Its two pages
may be coupled before the empty slots are added. -/
theorem pair_place (x : Hall c.F.C (c.X ◇ c.Y)) :
    run (layout₀) ((x.toCell ⊠ amp (cellO c.F.W (joint)) n) ⊠
      (cellO c.F.W Q ⊠ cellO c.F.W p.q.reg.post)) =
      (x ⊠ hallO c.F.C (c.join.tray p.t p.q).reg).toCell := by
  refine (pair_reference (W := c.F.W) (X := c.X.post) (Y := c.Y.post) (H := p.q.reg.post)
    hd (trays₀) idG x.toCell (cellO c.F.W p.q.reg.post)).trans ?_
  rw [par_id_id, run_id, Zone.toCell_pack, Zone.toCell_hallO]
  refine (weave_twice (X := c.X.post) (Y := c.Y.post)
    (x.toCell ⊠ (cellO c.F.W p.t.reg.post ⊠ cellO c.F.W p.q.reg.post))).trans ?_
  exact congrArg (fun z => x.toCell ⊠ z)
    ((HasCellAction.wired c.F.W).base_pair p.t.reg.post p.q.reg.post).symm

/-- Use the witness returned by `Installed.reference`. The reference
is unchanged through both extensions of the joint tray. -/
theorem pair_place_installed (a : Installed c m ε D)
    (W : SourceReference c) {t₀ : c.s.Tray} {q₀ : c.v.Tray}
    {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀)) (ht : W.t ≤ p.t) (hq : W.q ≤ p.q) :
    run (layout₀) ((a.ref.toCell ⊠ amp (cellO c.F.W (joint)) n) ⊠
      (cellO c.F.W Q ⊠ cellO c.F.W p.q.reg.post)) =
      (W.extend (p := p) ht hq).toCell := by
  rw [SourceReference.extend, hw, Installed.padded, thru_origin, thru_origin]
  exact pair_place hd a.ref

end
end SectionConjecture.LogBound.LeafLinks
