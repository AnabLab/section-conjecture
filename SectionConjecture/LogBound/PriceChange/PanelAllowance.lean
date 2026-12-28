import SectionConjecture.LogBound.PriceChange.ResetBlocks
import SectionConjecture.LogBound.PriceChange.TransportGate
import SectionConjecture.LogBound.ArchDecay.Composite

/-!
# Terminal costs on a physical panel

Trmean 57–60. The comparison on the scalar page and transport registers
also pays for both final actions on a full window. Neither the moving
registers nor the extra passive copies increase this bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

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

local instance terminalCostSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance terminalCostRecentering : GlobalRecentering := GlobalRecentering.holds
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
open ArchDecay (Within)
open scoped Matrix.Norms.L2Operator Kronecker

private theorem padRight {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    (Y : ThermalReg W.thermalScale) {N : X ⇝ X} {b : ℝ} (h : Within N b) :
    Within (N ⨷ (idG : Y ⇝ Y)) b := by
  have key (i : ι) (M : Matrix (X i) (X i) ℂ) :
      ‖M ⊗ₖ (1 : Matrix (Y i) (Y i) ℂ)‖ ≤ ‖M‖ :=
    (Matrix.l2_opNorm_kronecker_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg M) Matrix.l2_opNorm_one_le)
  exact ⟨fun ε hε => (h.1 ε hε).mono fun i hi => (key i (N.mat i)).trans hi,
    fun ε hε => (h.2 ε hε).mono fun i hi => (key i (N.back i)).trans hi⟩

private theorem paidId {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale} :
    Within (idG : X ⇝ X) 0 := by
  rw [MatrixIso.perm_idG]
  exact ArchDecay.perm _

private theorem resetWithin {ι : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
    (ρ : ∀ i, Equiv.Perm (X i)) {g : Y ⇝ Y} {b : ℝ} (h : Within g b) :
    Within (MatrixIso.perm (X := X) ρ ⨷ g) b := by
  have left : Within (MatrixIso.perm (X := X) ρ ⨷ (idG : Y ⇝ Y)) 0 := by
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    exact ArchDecay.perm _
  have joint := left.seq (interposed_within X h)
  rw [par_seq_par, seq_id, id_seq, zero_add] at joint
  exact joint

variable (s : Installation v i r n N X β ξ)

/-- A rate on the terminal of every original scalar page supplies the
joint bound on the two actions used by the rounded panel. -/
theorem panel_within {K : ℝ} (gate : ∀ j, ∃ b : ℝ,
    Within (W := (s.group.v j).F.W) (s.gate j) b ∧ b ≤ K * PeriodBounds.signal k r) :
    ∀ j, ∃ u t : ℝ, Within (W := (s.group.v j).F.W) ((s.panel j).T false) u ∧
      Within (W := (s.group.v j).F.W) ((s.panel j).T true) t ∧
      u + t ≤ PeriodBounds.signal k r * K := by
  intro j
  obtain ⟨b, hg, hb⟩ := gate j
  refine ⟨b, 0, ?_, paidId, ?_⟩
  · exact padRight _ (interposed_within _ hg)
  · rwa [add_zero, mul_comm]

set_option maxHeartbeats 400000 in
/-- The same rate works when the moving output is expressed in the
nominated coordinates, uniformly in the chosen change of axes. -/
theorem reset_within (input : ∀ j, s.ResetDigits j) {K : ℝ} (gate : ∀ j, ∃ b : ℝ,
    Within (W := (s.group.v j).F.W) (s.gate j) b ∧ b ≤ K * PeriodBounds.signal k r) :
    ∀ j, ∃ u t : ℝ, Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T false) u ∧
      Within (W := (s.group.v j).F.W) ((s.resetPanel input j).T true) t ∧
      u + t ≤ PeriodBounds.signal k r * K := by
  intro j
  obtain ⟨b, hg, hb⟩ := gate j
  let X := (s.group.v j).X.post
  let Y := s.H.post ◇ (s.group.v j).Y.post
  have h := resetWithin (W := (s.group.v j).F.W) (X := X) (Y := Y) (g := s.gate j)
    (b := b) (s.resetChange input j) hg
  have h₀ := padRight (W := (s.group.v j).F.W) (X := X ◇ Y) (ampR (X ◇ Y) s.p.q) h
  rw [s.resetPanel_last input j]
  exact ⟨b, 0, h₀, paidId, by rwa [add_zero, mul_comm]⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
