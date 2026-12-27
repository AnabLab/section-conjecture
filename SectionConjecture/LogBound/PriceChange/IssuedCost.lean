import SectionConjecture.LogBound.PriceChange.PhysicalCost
import SectionConjecture.LogBound.PriceChange.Charts

/-!
# Endpoint comparison for an issued column chart

Trcal 153–189 and 449–495. On the moving side the last gate acts on
the mode and scalar labels. The final reference gate can change
the marking just before placement. Measure the two errors on the old tray and
the displacement of the endpoints before taking the group sum.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.Columns.Charts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open LeafLinks JointPlan Flags ProductDisks BoundaryCosts.Physical
open HodgeBounds LeafPlacement LeafTemplates SourceReference
open scoped Classical

local instance issuedCostSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

private theorem restore_cast {ι : Type} {W : Env ι}
    {X Y M D Q H H' R Z : ThermalReg W.thermalScale} {n : ℕ}
    (hd : D = ampR (X ◇ M ◇ Y) n ◇ Q)
    (w : (X ◇ D) ◇ (Y ◇ R) ⇝ Z) (u : M ◇ H ⇝ R)
    (g : M ◇ Y ⇝ M ◇ Y) (h : H = H') :
    pairRestore (W := W) (X := X) (Y := M ◇ Y) hd w (scalarOrder Y u) g =
      pairRestore (W := W) (X := X) (Y := M ◇ Y) hd w
        (scalarOrder Y (h ▸ u : M ◇ H' ⇝ R)) g := by
  subst H'
  rfl

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {W : SourceReference c} {δ : ℝ} {s : ScalarInputs W δ}
    {t : c.s.Tray} {q : c.v.Tray} {ht : W.t ≤ t} {hq : s.q ≤ q}
    {z : UnitAddTorus (Fin d)} {x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg)}
    {m m' : Menu} {R : Type} {n : ℕ}
    {j : Columns (spool s ht hq z x) z m m' R n}
    {τ C ζ K : ℝ} {r : R → List ℝ} {fit : Fits (Sum.elim (pairSites k m m') r) τ}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ}
    (v : Charts j fit F hc K hz) {S : ℝ} (hS : 0 < S)
    (T : Bool → j.register ⇝ j.register) (U : j.register ⇝ j.register)

local notation "A₀" => issue v hS T U

set_option maxHeartbeats 400000 in
/-- Read a fixed common reference using a change of marking only
at the last gate. The scalar path remains on the other operand. -/
theorem issue_reference
    (hH : j.H = s.q.reg.post)
    (hu : ∀ b : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq b).toCell = run
        (scalarOrder c.Y.post (hH ▸ j.e : j.M ◇ s.q.reg.post ⇝ q.reg.post))
        (cold (c := c) (q₀ := s.q) j.M b))
    (g : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    {l : ℕ} {ε D η : ℝ} (a : Installed c l ε D)
    (hy : dist ((table c.F.C c.c.l).base c.v.I a.y) (c.v.place W.q W.b) ≤ η)
    {t₀ : c.s.Tray} {q₀ : c.v.Tray} {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀))
    (r : j.X ⇝ j.X)
    (href : run r (interpose j.M (F.value j.y)) = interpose j.M a.ref.toCell)
    (hT : T false = (idG ⨷ g) ⨷ idG)
    (hU : T true ⨟ U = r ⨷ idG) :
    |(A₀).geometric (spool s ht hq z x).b - W.reading| ≤
      δ + dist (run g (basePt j.M ⊠ a.z.cell)) (basePt j.M ⊠ a.y.cell) + η := by
  refine geometric_cost s ht hq z x (hH ▸ j.e : j.M ◇ s.q.reg.post ⇝ q.reg.post)
    hu g a hy (A₀) ?_ j.copies ?_
  · have term : (A₀).T true ⨟ (A₀).Q = r ⨷ idG := hU
    rw [term]
    have hi := (isometry_pack_right (amp (cellO c.F.W j.X) n)).comp
      (interpose_isometry (X := c.X.post) (Y := c.Y.post) j.M)
    have hu := PlacementMean.carry F hi j.y _ (fun _ => rfl)
    simp only [Function.comp_apply] at hu
    change run j.lay (run (r ⨷ idG)
      (F.value (fun i => interpose j.M (j.y i) ⊠ amp (cellO c.F.W j.X) n)) ⊠
      (cellO c.F.W j.Q ⊠ cellO c.F.W j.H)) = _
    rw [hu, run_par, href, run_id]
    exact scalarOrder_installed j.copies j.e j.origin a W hw ht (s.le.trans hq)
  · change invG j.lay ⨟ (T false ⨷ idG) ⨟ j.lay = _
    rw [hT]
    exact restore_cast (W := c.F.W) (X := c.X.post) (Y := c.Y.post) (M := j.M)
      (R := q.reg.post) (D := t.reg.post) (Z := ((c.X ◇ c.Y) ◇ (c.join.tray t q).reg).post)
      j.copies (trays (A := c.X) (R := c.Y) c.join t q) j.e g hH

set_option maxHeartbeats 400000 in
/-- Compare the actual split point with the old reading. The spare
register is identified with the old scalar tray just once, in the
equation saying how the column order realizes the tray inclusion. -/
theorem issue_cost
    (hH : j.H = s.q.reg.post)
    (hu : ∀ b : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq b).toCell = run
        (scalarOrder c.Y.post (hH ▸ j.e : j.M ◇ s.q.reg.post ⇝ q.reg.post))
        (cold (c := c) (q₀ := s.q) j.M b))
    (g : j.M ◇ c.Y.post ⇝ j.M ◇ c.Y.post)
    {l : ℕ} {ε D η : ℝ} (a : Installed c l ε D)
    (hy : dist ((table c.F.C c.c.l).base c.v.I a.y) (c.v.place W.q W.b) ≤ η)
    {t₀ : c.s.Tray} {q₀ : c.v.Tray} {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀))
    (href : F.value j.y = a.ref.toCell)
    (hT : T false = (idG ⨷ g) ⨷ idG)
    (hU : T true ⨟ U = idG) :
    |(A₀).geometric (spool s ht hq z x).b - W.reading| ≤
      δ + dist (run g (basePt j.M ⊠ a.z.cell)) (basePt j.M ⊠ a.y.cell) + η := by
  apply v.issue_reference hS T U hH hu g a hy hw idG _ hT
  · rw [par_id_id, hU]
  · rw [run_id, href]

end
end SectionConjecture.LogBound.PriceChange.Columns.Charts
