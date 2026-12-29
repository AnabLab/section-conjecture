import SectionConjecture.LogBound.LeafLinks.PairAlign
import SectionConjecture.LogBound.BoundaryCosts.Conversion

/-!
# Charging transport with a fresh mode and a passive tray

Trcal 449–495. Both finite representatives may use the old tray
jointly with the label. Compare with the two exact points on the
base, adjoining the origin on both the mode and the tray.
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

open JointPlan Flags ProductDisks BoundaryCosts.Physical

variable {P d : ℕ} {r : Regime} {k : ℝ} {c : ProductDisks.Chart r k P d}
    {M : ThermalReg c.F.W.thermalScale} {q₀ : c.v.Tray}

local notation "Active" => (M ◇ c.Y.post)
local notation "aug" => AuxiliaryCompletion c.F.C c.c.m c.Y

/-- The original finite approximation error is unchanged by
prepending the origin of the mode. -/
theorem cold_distance (M : ThermalReg c.F.W.thermalScale) (x : aug)
    (a : Hall c.F.C (c.Y ◇ q₀.reg)) :
    dist ((basePt M ⊠ x.cell) ⊠ basePt q₀.reg.post)
      (Stable.pure (cold (c := c) (q₀ := q₀) M a)) =
    dist ((table c.F.C c.c.l).base c.v.I x) (c.v.place q₀ a) := by
  have ho : (AuxiliaryCompletion.o c.F.C c.c.m q₀.reg).cell =
      (basePt q₀.reg.post : Stable (Cell c.F.W) q₀.reg.post) := by
    rw [AuxiliaryCompletion.o, AuxiliaryCompletion.cell_put, Zone.toCell_hallO]
    exact Stable.pure_basePt
  rw [dist_base_place x q₀ a, ← AuxiliaryCompletion.dist_cell, AuxiliaryCompletion.cell_pack,
    AuxiliaryCompletion.cell_put, ho, cold, Stable.pure_run,
    Stable.pure_pack]
  have h : Stable.pure (cellO c.F.W M) = (basePt M : Stable (Cell c.F.W) M) :=
    Stable.pure_basePt
  rw [h, ← run_inv_assoc, dist_run, dist_pack_left]

/-- Only the active register needs a transport estimate. The endpoint
errors are measured at the installed places on the original tray. -/
theorem cold_cost (g : Active ⇝ Active) (x y : aug)
    (a b : Hall c.F.C (c.Y ◇ q₀.reg)) :
    dist (run (g ⨷ idG) (cold (c := c) (q₀ := q₀) M a)) (cold (c := c) (q₀ := q₀) M b) ≤
      dist ((table c.F.C c.c.l).base c.v.I x) (c.v.place q₀ a) +
      dist (run g (basePt M ⊠ x.cell)) (basePt M ⊠ y.cell) +
      dist ((table c.F.C c.c.l).base c.v.I y) (c.v.place q₀ b) := by
  rw [← cold_distance M x a, ← cold_distance M y b, ← Stable.dist_pure, Stable.pure_run]
  refine (dist_triangle _ _ _).trans (add_le_add ?_ le_rfl)
  refine (dist_triangle _ (run (g ⨷ idG) ((basePt M ⊠ x.cell) ⊠ basePt q₀.reg.post)) _).trans_eq ?_
  rw [dist_run, dist_comm (Stable.pure _), run_par, run_id, dist_pack_right]

open SourceReference Installed

/-- Charge the movement on the chosen spool by the two errors and
the displacement of the exact, unpadded installed points. -/
theorem spool_cost {W₀ : SourceReference c} {δ : ℝ} (s : ScalarInputs W₀ δ)
    {t : c.s.Tray} {q : c.v.Tray} (ht : W₀.t ≤ t)
    (hq : s.q ≤ q) (z : UnitAddTorus (Fin d))
    (x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg))
    (u : M ◇ s.q.reg.post ⇝ q.reg.post)
    (hu : ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq a).toCell = run (scalarOrder c.Y.post u) (cold (c := c) (q₀ := s.q) M a))
    (g : Active ⇝ Active)
    {m : ℕ} {ε D η : ℝ} (a : Installed c m ε D)
    (hy : dist ((table c.F.C c.c.l).base c.v.I a.y) (c.v.place W₀.q W₀.b) ≤ η) :
    dist (onScalar (q₀ := s.q) (spool s ht hq z x) u g) (thru (s.le.trans hq) W₀.b).toCell ≤
      δ + dist (run g (basePt M ⊠ a.z.cell)) (basePt M ⊠ a.y.cell) + η := by
  rw [spool_distance s ht hq z x u hu g]
  refine (cold_cost (c := c) (q₀ := s.q) g a.z a.y s.split (thru s.le W₀.b)).trans ?_
  rw [place_thru, ← a.split]
  exact add_le_add (add_le_add s.split_le le_rfl) hy

open Schanuel.Pairing WindowErrors
attribute [local instance] Arch.nonzero

variable [NeZero P] {α : Type} {v v' : Term α}

/-- The geometric comparison for the converted reference. The
restoration gate here is the one of the paired layout with scalar
transport on the active labels. -/
theorem geometric_cost {W₀ : SourceReference c} {δ : ℝ} (s : ScalarInputs W₀ δ)
    {t : c.s.Tray} {q : c.v.Tray} (ht : W₀.t ≤ t)
    (hq : s.q ≤ q) (z : UnitAddTorus (Fin d))
    (x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg))
    (u : M ◇ s.q.reg.post ⇝ q.reg.post)
    (hu : ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq a).toCell = run (scalarOrder c.Y.post u) (cold (c := c) (q₀ := s.q) M a))
    (g : Active ⇝ Active)
    {m : ℕ} {ε D η : ℝ} (a : Installed c m ε D)
    (hy : dist ((table c.F.C c.c.l).base c.v.I a.y) (c.v.place W₀.q W₀.b) ≤ η)
    (A : Terms v v' (spool s ht hq z x))
    (place : run A.j (run (A.T true ⨟ A.Q) A.y ⊠ A.s) =
      (W₀.extend (p := spool s ht hq z x) ht (s.le.trans hq)).toCell)
    {Q : ThermalReg c.F.W.thermalScale} {n : ℕ}
    (hd : t.reg.post = ampR (c.X.post ◇ Active) n ◇ Q)
    (ha : restore A.program A.j = pairRestore (W := c.F.W) (X := c.X.post) (Y := Active)
      hd (trays (A := c.X) (R := c.Y) c.join t q) (scalarOrder c.Y.post u) g) :
    |A.geometric (spool s ht hq z x).b - W₀.reading| ≤
      δ + dist (run g (basePt M ⊠ a.z.cell)) (basePt M ⊠ a.y.cell) + η := by
  let U := A.T true ⨟ A.Q
  have h := geometric_applied (converted A U) W₀ ht (s.le.trans hq) rfl
  have align : run (restore A.program A.j)
      (beside (spool s ht hq z x) (spool s ht hq z x).b.toCell) =
      beside (spool s ht hq z x) (onScalar (q₀ := s.q) (spool s ht hq z x) u g) := by
    rw [ha]
    exact beside_pair (q₀ := s.q) (spool s ht hq z x) u g hd
  rw [converted_geometric, converted_applied A U rfl _ _ align] at h
  have hplace : run (converted A U).j ((converted A U).y ⊠ (converted A U).s) =
      (W₀.extend (p := spool s ht hq z x) ht (s.le.trans hq)).toCell := place
  rw [hplace, dist_self, add_zero] at h
  exact h.trans (spool_cost s ht hq z x u hu g a hy)

end
end SectionConjecture.LogBound.LeafLinks
