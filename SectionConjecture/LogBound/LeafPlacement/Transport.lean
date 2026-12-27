import SectionConjecture.LogBound.FinitePanels.Density
import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts

/-!
# Transporting a common tray approximation through all angles

Proof-NativePanel §4, physical column comparison. Pad the ideal
input with the same origins as the finite input. Equality of
matrices on the selected pages suffices at each angle.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open HodgeBounds
open scoped Alphabet

local instance : InterpolationSystem := recovery.sky
open FinitePanels

variable {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}

/-- A finite gate agrees with the collected motion extended by the
identity on the tray. The comparison is only required on selected pages. -/
def Agrees (t : s.Tray) (g : X ◇ t.reg ⇝ X ◇ t.reg) (m : Mov X X) : Prop :=
  ∀ᶠ i in F.C.U, g.mat i = (m.par (Mov.ident t.reg)).mat i

/-- Run the physical gate on the ideal input with unused slots at the origin. -/
theorem on_origin {t : s.Tray} {g : X ◇ t.reg ⇝ X ◇ t.reg} {m : Mov X X}
    (hg : Agrees t g m) (x : Hall F.C X) :
    run g (x ⊠ hallO F.C t.reg) = m.act F.C x ⊠ hallO F.C t.reg := by
  rw [← AdmissibleGate.act_hall]
  have h := Twist.act_congr (g := g.twist) (g' := (m.par (Mov.ident t.reg)).toTwist)
    (hg := g.active F.C) (hg' := (m.par (Mov.ident t.reg)).active F.C)
    hg (x ⊠ hallO F.C t.reg)
  refine h.trans ?_
  change (m.par (Mov.ident t.reg)).act F.C _ = _
  rw [Mov.act_par, Mov.act_ident]

/-- The finite and ideal placements retain their original distance exactly. -/
theorem carry {t : s.Tray} {g : X ◇ t.reg ⇝ X ◇ t.reg} {m : Mov X X}
    (hg : Agrees t g m) (x : Hall F.C (X ◇ t.reg)) (y : Hall F.C X) :
    dist (s.place t (run g x)) (Whole.solo F.C c.l s.I (m.act F.C y)) =
      dist (s.place t x) (Whole.solo F.C c.l s.I y) := by
  rw [← Whole.place_pack_o F.C c.l t, ← Whole.place_pack_o F.C c.l t y, ← on_origin hg]
  exact ((Whole.iso_place F.C c.l t).dist_eq _ _).trans
    (((isometry_run g).dist_eq x _).trans ((Whole.iso_place F.C c.l t).dist_eq _ _).symm)

/-- Choose the representatives once for the entire list, above the
prescribed tray. Larger trays remain available for other placements. -/
theorem choose {L : Type} [Finite L] (y : L → s.P X) (t₀ : s.Tray)
    {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) :
    ∃ t : s.Tray, t₀ ≤ t ∧ ∃ x : L → Hall F.C (X ◇ t.reg), ∀ (q : s.Tray) (h : t ≤ q) l,
      dist (s.place q (thru h (x l))) (y l) ≤ ε / 32 * R := by
  obtain ⟨t, ht, x, hx⟩ :=
    approximate (Z := fun _ => X) y t₀ (show 0 < ε / 32 * R by positivity)
  exact ⟨t, ht, x, fun _ h l => by rw [place_thru]; exact (hx l).1.le⟩

end
end SectionConjecture.LogBound.LeafPlacement
