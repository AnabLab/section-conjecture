import SectionConjecture.LogBound.LeafLinks.ColdCost
import SectionConjecture.LogBound.PriceChange.Repetition

/-!
# The installed comparison for the two active pages

Trcal 153–189, 449–495. Use the actual unamplified reference and the
two endpoint approximations on the old scalar tray. The conversion
on the right is required only on the reference, while on the left
the last gate acts on the mode and scalar labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction FinitePanels PassiveWindows
open LeafLinks JointPlan Flags ProductDisks BoundaryCosts.Physical
open SourceReference
open scoped Classical

local instance physicalSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {M : ThermalReg c.F.W.thermalScale} {W : SourceReference c} {δ : ℝ}

/-- For this marking, install the extra register without changing
any scalar sample, either endpoint, or the original cold vector. -/
theorem install_mode (s : ScalarInputs W δ) {Z : Safe c.F.C.mood}
    (hz : c.c.l.Radius.ok Z) :
    ∃ (q : c.v.Tray) (hq : s.q ≤ q) (u : Z.post ◇ s.q.reg.post ⇝ q.reg.post),
      run u (cellO c.F.W Z.post ⊠ cellO c.F.W s.q.reg.post) = cellO c.F.W q.reg.post ∧
      ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
        (thru hq a).toCell = run (R := ThermalReg c.F.W.thermalScale)
          (scalarOrder (W := c.F.W) c.Y.post u) (cold (c := c) (q₀ := s.q) Z.post a) := by
  obtain ⟨q, h, u, hu, ha⟩ := ScalarSteps.fresh_order (X := c.Y) s.q hz
  refine ⟨q, h, u, ?_, ha⟩
  rw [← (HasCellAction.wired c.F.W).base_pair]
  exact hu

variable [NeZero P]

local notation "Active" => (M ◇ c.Y.post)
local notation "Joint" => (c.X.post ◇ Active)

set_option maxHeartbeats 400000 in
/-- The full-array identity is retained verbatim. Apply the same
transport estimate to any compiled code and exponent. -/
theorem physical_cost (s : ScalarInputs W δ) {t : c.s.Tray} {q : c.v.Tray}
    (ht : W.t ≤ t) (hq : s.q ≤ q) (z : UnitAddTorus (Fin d))
    (x : Hall c.F.C (c.w.Belt c.F ◇ c.X ◇ t.reg))
    (u : M ◇ s.q.reg.post ⇝ q.reg.post)
    (he : run u (cellO c.F.W M ⊠ cellO c.F.W s.q.reg.post) = cellO c.F.W q.reg.post)
    (hu : ∀ a : Hall c.F.C (c.Y ◇ s.q.reg),
      (thru hq a).toCell = run (scalarOrder c.Y.post u) (cold (c := c) (q₀ := s.q) M a))
    (g : Active ⇝ Active)
    {m : ℕ} {ε D η : ℝ} (a : Installed c m ε D)
    (hy : dist ((table c.F.C c.c.l).base c.v.I a.y) (c.v.place W.q W.b) ≤ η)
    {t₀ : c.s.Tray} {q₀ : c.v.Tray} {h : c.join.tray t₀ q₀ ≤ c.join.tray W.t W.q}
    (hw : W.w = thru h (a.padded t₀ q₀))
    (B : OperandLetters.Design) (ref : B.J → Cell c.F.W (c.X.post ◇ c.Y.post))
    (href : B.reference.value ref = a.ref.toCell)
    {Q : ThermalReg c.F.W.thermalScale}
    (hd : t.reg.post = ampR Joint B.q ◇ Q)
    (G : B.I → beltP P c.w.m ◇ Joint ⇝ beltP P c.w.m ◇ Joint)
    (X : B.I → Cell c.F.W Joint) (Y : B.J → Cell c.F.W Joint)
    {R : ℝ} (A : ScanReading.Compiled c.F.W (beltP P c.w.m ◇ Joint ◇ ampR Joint B.q)
      (B.pair.term R false) (B.pair.term R true))
    (T : Bool → Joint ◇ ampR Joint B.q ⇝ Joint ◇ ampR Joint B.q)
    (U : Joint ◇ ampR Joint B.q ⇝ Joint ◇ ampR Joint B.q)
    (hT : T false = (idG ⨷ g) ⨷ idG)
    (hU : run (T true ⨟ U) (repeated (c := c) B Y) =
      repeated (c := c) B fun j => interpose M (ref j)) :
    let p := spool s ht hq z x
    let j := pairLayout (W := c.F.W) (X := c.X.post) (Y := Active) hd
      (trays (A := c.X) (R := c.Y) c.join t q) (scalarOrder c.Y.post u)
    let b := cellO c.F.W Q ⊠ cellO c.F.W s.q.reg.post
    ∀ full : transfer (width c) p.program.x.toCell = augment j b (array (c := c) B G X),
    |(physicalTerms (p := p) (X := Joint) (Z := Q ◇ s.q.reg.post)
      B G X Y j b full A T U).geometric p.b - W.reading| ≤
      δ + dist (run g (basePt M ⊠ a.z.cell)) (basePt M ⊠ a.y.cell) + η := by
  intro p j b full
  refine geometric_cost s ht hq z x u hu g a hy
    (physicalTerms (p := p) (X := Joint) (Z := Q ◇ s.q.reg.post)
      B G X Y j b full A T U) ?_ hd ?_
  · change run j (run (T true ⨟ U) (repeated (c := c) B Y) ⊠ b) = _
    rw [hU]
    exact repeated_installed (p := p) u he a W hw ht (s.le.trans hq) B ref href hd
  · change invG j ⨟ (T false ⨷ idG) ⨟ j = _
    rw [hT]
    rfl

end
end SectionConjecture.LogBound.PriceChange
