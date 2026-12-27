import SectionConjecture.LogBound.PriceChange.ResetRay
import SectionConjecture.LogBound.PriceChange.ResetSource

/-!
# Reading the nominated layout at an issued H marking

Trmark 269–319 and trmean 23–35. Keep one given digit instruction
and use the joint identification of the internal link only at the
installation of the reference.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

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

local instance resetInputSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetInputRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry} {i : Request h d × Test}
    {r n N : ℕ} {X : Γ → ℝ} {β ξ : ℝ}

open Plant.Readings (count count_pos)
open WindowErrors Volume OperandTests
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

namespace Installation

variable (s : Installation v i r n N X β ξ)

open Grid (ScaleCap)

set_option maxHeartbeats 400000 in
/-- The `Represents` conclusion of the common layout and the reference
identity of the selected cast give the point equations of the reset panel.
The moving permutation is extended on this paired job's own register. -/
def resetDigitsOfRay (j : Fin (count Γ m i))
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {x : a.c.fuel.A Y}
    (l : Link ((v.pairAt i j).seed s.ha s.inner) x ξ) (q : FlagMetric.RayCharts Y) (time : ℕ)
    (d₀ : DigitLayout (s.group.v j).X.toReg s.H.toReg (s.group.v j).Y.toReg
      (pairSites k s.m₀ s.m₁) (fun z => (s.u z).map (k * ·)))
    {E : Y ≃ (v.pairAt i j).moving.Y × (v.pairAt i j).scalar.Y}
    (hd : d₀.Represents
      (PriceChange.menuPair (RecoveryOrders.K (fest a.c.fuel.ink (melodies k η)) s.b.n)
        (RecoveryOrders.K (fest a.c.fuel.ink ((v.pairAt i j).seed s.ha s.inner).M') s.b.n)
        ((v.pairAt i j).seed s.ha s.inner).d.meal ((v.pairAt i j).seed s.ha s.inner).d'.meal
        (s.hm j) (s.hm' j)) s.pick
      (PriceChange.rayReference k (pageLen a.c.fuel.B s.b.n) (melodies k η s.b.n)
        (((v.pairAt i j).seed s.ha s.inner).M' s.b.n)
        ((v.pairAt i j).seed s.ha s.inner).d ((v.pairAt i j).seed s.ha s.inner).d' E q J time))
    (ρ : Equiv.Perm (v.pairAt i j).moving.Y)
    (hE : l.e.toEquiv.trans (ρ.prodCongr (Equiv.refl (v.pairAt i j).scalar.Y)) = E)
    (href : (s.A j).ref = JointCast.warm (fest a.c.fuel.ink (melodies k η))
      (fest a.c.fuel.ink ((v.pairAt i j).seed s.ha s.inner).M')
      ((v.pairAt i j).seed s.ha s.inner).d ((v.pairAt i j).seed s.ha s.inner).d' s.b.n
      (.perm l.e.toEquiv (q.expr J (time * ScaleCap.width)))) :
    s.ResetDigits j :=
  ⟨d₀, ρ, PriceChange.DigitLayout.Represents.resetAt (t := time) (T := s.H.toReg) (a := d₀)
    (E := E) (pick := s.pick) (u := fun z => (s.u z).map (k * ·)) (ref := (s.A j).ref)
    l q s.b.n (s.hm j) (s.hm' j) hd ρ hE href⟩

end Installation

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
