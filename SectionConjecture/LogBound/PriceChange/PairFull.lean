import SectionConjecture.LogBound.PriceChange.Full
import SectionConjecture.LogBound.LeafLinks.ProductGate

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
    (s : L → LeafColumns.Source c.F c.X) (θ : Circle → Spin)
    (hp : p.x = LeafColumns.array (c := c) s θ z E p.t)
    {Q Y H : ThermalReg c.F.W.thermalScale} (b : Y ◇ H ⇝ (c.Y ◇ p.q.reg).post)
    (hd : p.t.reg.post = ampR (c.X.post ◇ Y) n ◇ Q)
    (y : Cell c.F.W Y) (hy : p.a.toCell = run b (y ⊠ cellO c.F.W H))

open LeafLinks

local notation "X₁" => (c.X.post ◇ Y)
local notation "order₁" => pairLayout (W := c.F.W) (X := c.X.post) (Y := Y)
  (H := H) hd (trays (A := c.X) (R := c.Y) c.join p.t p.q) b
local notation "spare" => cellO c.F.W Q ⊠ cellO c.F.W H


omit [NeZero P] in
/-- The belt gate of the column is the moving gate tensored with the
identity on the entire moving tray. -/
private theorem belt_padding (l : L) (t : c.s.Tray) (z : UnitAddTorus (Fin d)) :
    ((s l).tracks.tensor (LeafColumns.Tracks.identity c.F t.reg)).belt c.w.all
        (fun i j => θ (c.α z * c.τ i * Window.sample j)) =
      invG assocG ⨟ (active c (s l) θ z ⨷ idG) ⨟ assocG := by
  let a : ∀ i, c.w.all i → Spin := fun i j => θ (c.α z * c.τ i * Window.sample j)
  exact block_tensor_id_assoc (B := c.w.Belt c.F) (X := c.X) (D := t.reg)
    (fun i j => ((s l).tracks.gate (fun _ => a i j)).mat i) _ _
    ((s l).tracks.belt_mat c.w.all a) (fun _ => rfl)

include hp hy in
/-- The whole sampled array with both pages in the active register.
The tray remnants are at their origins. -/
theorem pair_full :
    transfer (width c) p.program.x.toCell = augment (order₁) (spare)
      (E.value fun l => (besideGate _ (besideGate Y (LeafLinks.sampled c (s l) θ z))).enter
        (cellO c.F.W (beltP P c.w.m) ⊠ (((s l).x.toCell ⊠ y) ⊠ amp (cellO c.F.W X₁) n))) := by
  have hF : Isometry fun x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ p.t.reg) =>
      transfer (width c) (joined c.w c.join p.t p.q x p.a).toCell :=
    (isometry_transfer (width c)).comp (Zone.isometry_toCell.comp
      ((isometry_run _).comp ((isometry_run _).comp (isometry_pack_right p.a))))
  change transfer (width c) (joined c.w c.join p.t p.q p.x p.a).toCell = _
  rw [hp, LeafColumns.array]
  refine (SignalTerms.Tree.map_value hF _ E).trans
    (Eq.trans ?_ (SignalTerms.Tree.map_value (preserves (order₁) (spare)) _ E).symm)
  apply congrArg E.value
  funext l
  simp only [Function.comp_apply]
  rw [belt_padding s θ l p.t z, joined, Zone.toCell_run, Zone.toCell_run, Zone.toCell_pack,
    Zone.toCell_run, Zone.toCell_pack, Zone.toCell_pack, Zone.toCell_hallO, Zone.toCell_hallO, hy]
  have h := pair_transfer (W := c.F.W) (m := c.w.m) (width c) hd
    (trays (A := c.X) (R := c.Y) c.join p.t p.q) b
    (AdmissibleGate.toDoor (active c (s l) θ z)) (s l).x.toCell y (cellO c.F.W H)
  exact h

include hp in
/-- The full equality for the product of the two preparation trees.
Only the evaluated scalar tree enters the finite factors. -/
theorem pair_columns {R : Type} (F : SignalTerms.Tree R)
    (h : R → Y ⇝ Y) (a : R → Cell c.F.W Y)
    (ha : p.a.toCell = run b ((F.value fun r => run (h r) (a r)) ⊠ cellO c.F.W H)) :
    transfer (width c) p.program.x.toCell = augment (order₁) (spare)
      ((PlacementMean.product E F).value fun l =>
        (besideGate _ (pairedGate (LeafLinks.sampled c (s l.1) θ z) (h l.2))).enter
          (cellO c.F.W (beltP P c.w.m) ⊠
            (((s l.1).x.toCell ⊠ a l.2) ⊠ amp (cellO c.F.W X₁) n))) := by
  have hv := paired_value E F (fun l => LeafLinks.sampled c (s l) θ z) h
    (cellO c.F.W (beltP P c.w.m)) (fun l => (s l).x.toCell) a (amp (cellO c.F.W X₁) n)
  rw [← hv]
  exact pair_full s θ hp b hd _ ha

end
end SectionConjecture.LogBound.PriceChange
