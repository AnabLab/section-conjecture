import SectionConjecture.LogBound.PriceChange.Full
import SectionConjecture.LogBound.LeafLinks.PairOrder

/-!
# Sampling on the joint active register

Trwindow 209–221 and 314–355. The same scalar page is used at
every moving leaf and remains active for the final transport.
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

local instance termSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d n : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {L : Type} {E : SignalTerms.Tree L}
    {J K : Type} [Field K] [Fintype J] {Y : c.ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {units : L → ∀ i, (Matrix (Y i) (Y i) (Puiseux J K))ˣ}
    {port : Circle → Port J K .arch}
    (S : Factors.SampledLeaves p z E Y units port)
    (s : L → LeafColumns.Source c.F c.X) (θ : Circle → Spin)
    (hg : ∀ l u, S.gate l u = LeafColumns.column (s l).tracks p.t (fun _ => θ u))
    (hx : ∀ l, S.x l = (s l).x ⊠ hallO c.F.C p.t.reg)
    {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR (c.X.post ◇ c.Y.post) n ◇ Q)
    (y : Cell c.F.W c.Y.post) (hy : p.a.toCell = y ⊠ cellO c.F.W p.q.reg.post)

open LeafLinks

local notation "X₁" => (c.X.post ◇ c.Y.post)
local notation "order₁" => pairLayout (W := c.F.W) (X := c.X.post) (Y := c.Y.post)
  (H := p.q.reg.post) hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) idG
local notation "spare" => cellO c.F.W Q ⊠ cellO c.F.W p.q.reg.post

include hg hx hy in
/-- An individual sampled column leaves the scalar page unchanged. -/
theorem pair_link (l : L) :
    transfer (width c)
      (joined c.w c.join p.t p.q (run (S.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ S.x l)) p.a).toCell =
    augment (order₁) (spare)
      ((besideGate _ (besideGate c.Y.post (LeafLinks.sampled c (s l) θ z))).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ (((s l).x.toCell ⊠ y) ⊠ amp (cellO c.F.W X₁) n))) := by
  rw [hx, active_eq S s θ hg, joined, Zone.toCell_run, Zone.toCell_run, Zone.toCell_pack,
    Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack, Zone.toCell_hallO, Zone.toCell_hallO, hy]
  have h := pair_transfer (W := c.F.W) (m := c.w.m) (width c) hd
    (trays (A := c.X) (R := c.Y) c.join p.t p.q) idG
    (AdmissibleGate.toDoor (active c (s l) θ z)) (s l).x.toCell y (cellO c.F.W p.q.reg.post)
  rw [run_id] at h
  exact h

include hg hx hy in
/-- The whole array with both pages in the active register. Moving
and scalar tray remnants are at their origins. -/
theorem pair_full :
    transfer (width c) p.program.x.toCell = augment (order₁) (spare)
      (E.value fun l => (besideGate _ (besideGate c.Y.post (LeafLinks.sampled c (s l) θ z))).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ (((s l).x.toCell ⊠ y) ⊠ amp (cellO c.F.W X₁) n))) := by
  have hF : Isometry fun x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ p.t.reg) =>
      transfer (width c) (joined c.w c.join p.t p.q x p.a).toCell :=
    (isometry_transfer (width c)).comp (Zone.isometry_toCell.comp
      ((isometry_run _).comp ((isometry_run _).comp (isometry_pack_right p.a))))
  have h := SignalTerms.Tree.map_value hF
    (fun l => run (S.v l) (hallO c.F.C (c.w.Belt c.F) ⊠ S.x l)) E
  rw [← S.hx] at h
  refine h.trans (Eq.trans ?_ (SignalTerms.Tree.map_value (preserves (order₁) (spare)) _ E).symm)
  exact congrArg E.value (funext (pair_link S s θ hg hx hd y hy))

end
end SectionConjecture.LogBound.PriceChange
