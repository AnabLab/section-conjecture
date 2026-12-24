import SectionConjecture.LogBound.ProductDisks.Book
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof

/-!
# Reading an analytic window in the finite register

Section 21 (`eq:mean5`) and Appendix A. Use [M]'s finite-stage
formula on the entire register. The Fourier transform precedes
the arithmetic scan and the target uses the passive frequency
origin in the same auxiliary registers.
-/

namespace SectionConjecture.LogBound.FinitePanels

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {F : Pod ι} {c : Pitch F}
    {s v u : c.Stock} {X Y : Safe F.C.mood} (w : Board ι)

/-- At finite representatives of the joint array and target, one
term of the analytic error is an actual distance between cells. -/
theorem scan_eq (p : Fin w.P) (t : s.Tray)
    (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) (y : Hall F.C (X ◇ t.reg)) :
    dist (w.I p (s.bends t x)) (s.copies (w.Rack F) (s.place t y)) =
      dist (scan (W := F.W) (m := w.m) (X := (X ◇ t.reg).post) p
        (run (dftGate w.N ⨷ idG) x.toCell)) (hallO F.C (w.Rack F) ⊠ y).toCell := by
  obtain ⟨z, hz, he⟩ := w.I_bends_cell p t x
  rw [hz, copies_place, (iso_bends t).dist_eq, ← he]
  exact (Zone.isometry_toCell.dist_eq _ _).symm

variable (h : Couple s v u) (t : s.Tray) (q : v.Tray)

/-- Interleave the moving and scalar trays only after forming the
actual sampled array. No frequency changes occur in this step. -/
def joined (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) (z : Hall F.C (Y ◇ q.reg)) :
    Hall F.C (w.Belt F ◇ (X ◇ Y) ◇ (h.tray t q).reg) :=
  run (idG ⨷ weaveG) (run assocG (x ⊠ z))

/-- The split target on exactly the same pair of trays. -/
def centre (y : Hall F.C (X ◇ t.reg)) (b : Hall F.C (Y ◇ q.reg)) :
    Hall F.C ((X ◇ Y) ◇ (h.tray t q).reg) :=
  run weaveG (y ⊠ b)

/-- The joint comparison with both passive factors still present. -/
theorem joined_eq (p : Fin w.P)
    (x : Hall F.C (w.Belt F ◇ X ◇ t.reg)) (z : Hall F.C (Y ◇ q.reg))
    (y : Hall F.C (X ◇ t.reg)) (b : Hall F.C (Y ◇ q.reg)) :
    dist (w.I p (h.attach (s.bends t x) (v.place q z)))
      (u.copies (w.Rack F) (h.tensor (s.place t y) (v.place q b))) =
      dist (scan (W := F.W) (m := w.m) (X := ((X ◇ Y) ◇ (h.tray t q).reg).post) p
        (run (dftGate w.N ⨷ idG) (joined w h t q x z).toCell))
        (hallO F.C (w.Rack F) ⊠ centre h t q y b).toCell := by
  rw [h.attach_bends, h.tensor_place]
  exact scan_eq w p (h.tray t q) (joined w h t q x z) (centre h t q y b)

end
end SectionConjecture.LogBound.FinitePanels
