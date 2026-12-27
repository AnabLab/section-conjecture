import SectionConjecture.LogBound.LeafLinks.PairOrder
import SectionConjecture.LogBound.LeafLinks.ScalarOrder
import SectionConjecture.LogBound.ScalarSteps.TaylorSlot

/-!
# The restoration gate on a pair of active pages

Trwindow 314–355 and trcal 449–495. The moving input may be coupled
with the amplifier slots, and the scalar labels with their old tray.
The Taylor gate acts on the extra modes and the labels only.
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

variable {ι : Type} {W : Env ι} {X D Q Y H R Z : ThermalReg W.thermalScale}
  {n : ℕ}

/-- Move the scalar coordinates in the active pair, leaving the
amplifier copies and the two spare trays fixed. -/
def pairRestore (hd : D = ampR (X ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R) (g : Y ⇝ Y) : Z ⇝ Z :=
  let j := pairLayout hd w b
  invG j ⨟ (((idG ⨷ g) ⨷ idG) ⨷ idG) ⨟ j

/-- The placement equality used by the conversion estimate. The
scalar ordering can be chosen independently of the moving tray. -/
theorem pair_align (hd : D = ampR (X ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ R ⇝ Z) (b : Y ◇ H ⇝ R)
    (g : Y ⇝ Y) (x : Cell W (X ◇ D)) (y : Cell W R) :
    run (pairRestore hd w b g) (run w (x ⊠ y)) =
      run w (x ⊠ run (invG b ⨟ (g ⨷ idG) ⨟ b) y) := by
  subst D
  change run (invG (pairOrder w b) ⨟ (((idG ⨷ g) ⨷ idG) ⨷ idG) ⨟ pairOrder w b)
    (run w (x ⊠ y)) = _
  unfold pairOrder weaveG wakeG
  circuit

/-- Compute the scalar displacement before reordering both ends back
to the actual tray. -/
theorem distance_on_tray (b : Y ◇ H ⇝ R) (g : Y ⇝ Y) (x y : Cell W (Y ◇ H)) :
    dist (run (invG b ⨟ (g ⨷ idG) ⨟ b) (run b x)) (run b y) =
      dist (run (g ⨷ idG) x) y := by
  rw [run_seq, run_inv, run_seq, dist_run]

section Physical

open JointPlan Flags ProductDisks BoundaryCosts.Physical.Installed

variable {P d : ℕ} {r : Regime} {k : ℝ} {c : ProductDisks.Chart r k P d}
    {M : ThermalReg c.F.W.thermalScale} {q₀ : c.v.Tray}

local notation "Active" => (M ◇ c.Y.post)

/-- The gate applied to the actual scalar operand. It removes the
fresh slot, acts on the active labels with that slot, then restores it. -/
def onScalar (p : Factors c) (u : M ◇ q₀.reg.post ⇝ p.q.reg.post)
    (g : Active ⇝ Active) : Cell c.F.W (c.Y ◇ p.q.reg).post :=
  let b := scalarOrder c.Y.post u
  run (invG b ⨟ (g ⨷ idG) ⨟ b) p.b.toCell

private theorem beside_trays (p : Factors c) (x : Cell c.F.W (c.Y ◇ p.q.reg).post) :
    beside p x = run (trays (A := c.X) (R := c.Y) c.join p.t p.q)
      ((p.y.toCell : Cell c.F.W (c.X.post ◇ p.t.reg.post)) ⊠ x) := rfl

/-- The physical placement equation, with the amplifier and the
scalar order of the issued program. -/
theorem beside_pair (p : Factors c) (u : M ◇ q₀.reg.post ⇝ p.q.reg.post)
    (g : Active ⇝ Active) {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR (c.X.post ◇ Active) n ◇ Q) :
    run (pairRestore (W := c.F.W) (X := c.X.post) (Y := Active) hd
        (trays (A := c.X) (R := c.Y) c.join p.t p.q) (scalarOrder c.Y.post u) g)
      (beside p p.b.toCell) =
      beside p (onScalar (q₀ := q₀) p u g) := by
  have h := pair_align (W := c.F.W) (X := c.X.post) (Y := Active)
    (D := p.t.reg.post) (R := (c.Y ◇ p.q.reg).post) (H := q₀.reg.post)
    hd (trays (A := c.X) (R := c.Y) c.join p.t p.q)
    (scalarOrder c.Y.post u) g p.y.toCell p.b.toCell
  rw [beside_trays, beside_trays]
  exact h

/-- Insert the empty transport register before the labels, retaining
any coupling between the labels and the old tray. -/
def cold (M : ThermalReg c.F.W.thermalScale) (x : Hall c.F.C (c.Y ◇ q₀.reg)) :
    Cell c.F.W ((M ◇ c.Y.post) ◇ q₀.reg.post) :=
  run (invG assocG) (cellO c.F.W M ⊠ x.toCell)

open SourceReference

variable {W₀ : SourceReference c} {δ : ℝ} (s : ScalarInputs W₀ δ)

/-- Compare before installing the mode in the scalar tray. Keep the
old scalar tray intact on both the split and transported sides. -/
theorem spool_distance {t : c.s.Tray} {q : c.v.Tray} (ht : W₀.t ≤ t)
    (hq : s.q ≤ q) (z : UnitAddTorus (Fin d))
    (x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg))
    (u : M ◇ s.q.reg.post ⇝ q.reg.post)
    (hu : ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq a).toCell = run (scalarOrder c.Y.post u)
        (cold (c := c) (q₀ := s.q) M a))
    (g : Active ⇝ Active) :
    dist (onScalar (q₀ := s.q) (spool s ht hq z x) u g) (thru (s.le.trans hq) W₀.b).toCell =
      dist (run (g ⨷ idG) (cold (c := c) (q₀ := s.q) M s.split))
        (cold (c := c) (q₀ := s.q) M (thru s.le W₀.b)) := by
  have he : thru (s.le.trans hq) W₀.b = thru hq (thru s.le W₀.b) := by
    apply (Whole.iso_place c.F.C c.c.l q).injective
    exact (place_thru (s.le.trans hq) W₀.b).trans
      ((place_thru hq (thru s.le W₀.b)).trans (place_thru s.le W₀.b)).symm
  let b := scalarOrder c.Y.post u
  change dist (run (invG b ⨟ (g ⨷ idG) ⨟ b) (thru hq s.split).toCell) _ = _
  rw [he, hu, hu]
  exact distance_on_tray (W := c.F.W) b g _ _

end Physical

end
end SectionConjecture.LogBound.LeafLinks
