import SectionConjecture.LogBound.LeafLinks.TransportPlacement
import SectionConjecture.LogBound.PriceChange.PhysicalTerms

/-!
# The reference operand on extended trays

Trmean 26–31 and trcal 153–189. Both the passive amplifier copies and
the fresh modes can be placed after evaluating the whole reference.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open scoped Classical

local instance placeSky : InterpolationSystem := recovery.sky

open LeafLinks

variable {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}

theorem interpose_isometry (M : ThermalReg W.thermalScale) :
    Isometry (interpose (X := X) (Y := Y) M) :=
  (isometry_run _).comp (isometry_pack_right (cellO W M))


open SurfaceEnergy.JetCost Construction JointPlan Flags
open ProductDisks BoundaryCosts.Physical

variable {w : Regime} {k ε A : ℝ} {P d m : ℕ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {Q M H : ThermalReg c.F.W.thermalScale}
    (e : M ◇ H ⇝ p.q.reg.post)
    (he : run e (cellO c.F.W M ⊠ cellO c.F.W H) = cellO c.F.W p.q.reg.post)

local notation "joint" => c.X.post ◇ M ◇ c.Y.post

include he in
/-- The right operand of `physicalTerms` is exactly the joint
reference on the installed tray when the designated leaves evaluate
to it in page coordinates. This includes the single-template case. -/
theorem repeated_installed (a : Installed c m ε A)
    (W : SourceReference c) {t₀ : c.s.Tray} {q₀ : c.v.Tray}
    {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀)) (ht : W.t ≤ p.t) (hq : W.q ≤ p.q)
    (B : OperandLetters.Design) (y : B.J → Cell c.F.W (c.X.post ◇ c.Y.post))
    (hy : B.reference.value y = a.ref.toCell)
    (hd : p.t.reg.post = ampR (c.X.post ◇ M ◇ c.Y.post) B.q ◇ Q) :
    run (pairLayout (W := c.F.W) (X := c.X.post) (Y := M ◇ c.Y.post)
      hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) (scalarOrder c.Y.post e))
      (repeated (c := c) B (fun j => interpose M (y j)) ⊠ (cellO c.F.W Q ⊠ cellO c.F.W H)) =
      (W.extend (p := p) ht hq).toCell := by
  have hi := (isometry_pack_right (amp (cellO c.F.W (joint)) B.q)).comp
    (interpose_isometry (X := c.X.post) (Y := c.Y.post) M)
  have hu := (PlacementMean.carry B.reference hi y _ (fun _ => rfl)).trans
    (congrArg (fun x => interpose M x ⊠ amp (cellO c.F.W (joint)) B.q) hy)
  simp only [Function.comp_apply] at hu
  rw [repeated, hu]
  exact scalarOrder_installed hd e he a W hw ht hq

end
end SectionConjecture.LogBound.PriceChange
