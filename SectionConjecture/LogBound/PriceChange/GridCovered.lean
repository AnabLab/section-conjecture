import SectionConjecture.LogBound.PriceChange.GridSource
import SectionConjecture.LogBound.MarkedCatalogue.AlignedRadius
import SectionConjecture.LogBound.ArchDecay.Window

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

local instance gridCoverSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance coverRecentering : GlobalRecentering := GlobalRecentering.holds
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

open OperandLetters PriceRows

variable {σ : ℝ} (s : Installation v i r n N X (σ / 4) ξ)
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)

local notation "grid₀" => gridSource s perm hn he p hσ

/-- The identity gate has the common bound zero. -/
private theorem within_idG {ι' : Type} {W' : Env ι'} (Y : ThermalReg W'.thermalScale) :
    ArchDecay.Within (idG : Y ⇝ Y) 0 :=
  ArchDecay.Within.of_norm_le
    (.of_forall fun _ => by rw [zero_div, Real.exp_zero]; exact Matrix.l2_opNorm_one_le)
    (.of_forall fun _ => by rw [zero_div, Real.exp_zero]; exact Matrix.l2_opNorm_one_le)

/-- `ArchDecay.window` at one window of a program compiled on an active product,
with the identity as its last isometry. -/
private theorem terms_covered {P₀ d₀ : ℕ} [NeZero P₀] {w₀ : Regime} {k₀ : ℝ}
    {c : ProductDisks.Chart w₀ k₀ P₀ d₀} {q₀ : Factors c} {α₀ : Type} {u₀ v₀ : Term α₀}
    (t : PassiveWindows.Terms u₀ v₀ q₀) (wnd : Fin P₀) {L C H K a₀ b₀ : ℝ} {o : α₀}
    {rr : Bool → ℝ} {V : α₀ → (beltP P₀ c.w.m ◇ t.X) ⇝ (beltP P₀ c.w.m ◇ t.X)}
    {G₀ : ScanReading.Product c.F.W t.X} (hL : 0 < L) (hC : 0 < C)
    (hG : ArchDecay.Rate G₀ (L * C)) (hu : u₀.Sealed o (rr false))
    (hv : v₀.Sealed o (rr true)) (ho : V o = idG)
    (hA : t.A = ((ScanReading.Product.origin c.F.W (beltP P₀ c.w.m)).prod G₀).compile hu hv ho)
    (hr : ∀ b, rr b ≤ L * H) (ht : ArchDecay.Within (t.T false) a₀)
    (ht' : ArchDecay.Within (t.T true) b₀) (hq : t.Q = idG) (hk : a₀ + b₀ ≤ L * K) :
    ArchDecay.Covered (WireDecay.decay hC H K) L (t.program.entry wnd).forward := by
  have hq' : ArchDecay.Within ((idG : rackP c.w.m ⇝ rackP c.w.m) ⨷ t.Q) 0 := by
    rw [hq]
    exact interposed_within _ (within_idG _)
  have h := ArchDecay.window wnd hL hC hG hu hv ho hr ht ht' hq' (by linarith)
  rw [← hA] at h
  exact h

section Panels

variable (A : ∀ j : Fin (count Γ m i),
    Panel (s.group.v j) s.z (scaled_pair_fits s.p.fit s.positive) (.leaf s.pick)
      s.p.q s.p.hc s.p.K s.p.hz r s.hs ξ (X (Plant.Readings.entry Γ m i j).1)
      (s.endpoint j))

local notation "lift₀" => (fun j => Prod.fst (Plant.Readings.entry Γ m i j))

local notation "src₀" =>
  Panel.marked (g := s.group) (endpoint := s.endpoint) X lift₀ A perm hn s.hξ s.p.close he
local notation "terms₀" => MarkedSource.roundedTerms src₀
  (Panel.marked_sealed_left (g := s.group) (endpoint := s.endpoint) X lift₀ A perm hn s.hξ s.p.close he)
  (Panel.marked_sealed_right (g := s.group) (endpoint := s.endpoint) X lift₀ A perm hn s.hξ s.p.close he)
  (Panel.marked_clip (g := s.group) (endpoint := s.endpoint) X lift₀ A perm hn s.hξ s.p.close he)
  p (gridMargin k (σ / 4) (σ / 2) 0 r)

include hσ in
/-- A single decay estimate for all the windows, with arbitrary final
actions satisfying the two post-processing rates. -/
theorem panel_grid_covered {H₁ C₁ K₁ : ℝ}
    (hc : 0 < C₁) (cost : s.design.pair.scoreBound ≤ H₁) (rate : s.p.C ≤ C₁)
    (gates : ∀ j, ∃ a₀ b₀ : ℝ,
      ArchDecay.Within (W := (s.group.v j).F.W) ((A j).T false) a₀ ∧
      ArchDecay.Within (W := (s.group.v j).F.W) ((A j).T true) b₀ ∧ a₀ + b₀ ≤ PeriodBounds.signal k r * K₁) :
    ∀ l, ArchDecay.Covered (WireDecay.decay hc (H₁ + σ / 4) K₁) (PeriodBounds.signal k r)
      ((PassiveWindows.programs (terms₀) perm) l).forward := by
  intro l
  show ArchDecay.Covered _ _ (((terms₀) (PassiveWindows.labels s.group perm l).1).program.entry
    (PassiveWindows.labels s.group perm l).2).forward
  generalize PassiveWindows.labels s.group perm l = jw
  obtain ⟨j, wnd⟩ := jw
  obtain ⟨a₀, b₀, ha, hb, hab⟩ := gates j
  have hL : 0 < PeriodBounds.signal k r := s.hs
  have hδ := (gridMargin_half hσ a.c.large 0 r).1
  have step : gridMargin k (σ / 4) (σ / 2) 0 r ≤ σ / 4 * PeriodBounds.signal k r :=
    le_of_eq (by unfold gridMargin; ring)
  have hrad (b : Bool) :
      PriceRows.align p (gridMargin k (σ / 4) (σ / 2) 0 r)
          (s.design.pair.radius (PeriodBounds.signal k r) b) ≤
        PeriodBounds.signal k r * (H₁ + σ / 4) :=
    (le_abs_self _).trans (s.design.pair.aligned_radius hL hδ step cost b)
  have hrate := pull_both_rate (A j).charts.agree (A j).charts.system
    (A j).charts.warm (mul_pos hL hc) ((A j).bounds.rate.trans
      (pow_le_pow_left₀ (mul_nonneg hL.le s.p.hc.le) (mul_le_mul_of_nonneg_left rate hL.le) 2))
    s.p.q
  have hT : ((terms₀) j).T = (A j).T := rfl
  have ha' : ArchDecay.Within (((terms₀) j).T false) a₀ := hT ▸ ha
  have hb' : ArchDecay.Within (((terms₀) j).T true) b₀ := hT ▸ hb
  exact terms_covered (rr := fun b => PriceRows.align p (gridMargin k (σ / 4) (σ / 2) 0 r)
      (s.design.pair.radius (PeriodBounds.signal k r) b)) ((terms₀) j) wnd hL hc hrate
    (PriceRows.alignTerm_sealed p _ ((A j).charts.physical_sealed s.hs false))
    (PriceRows.alignTerm_sealed p _ ((A j).charts.physical_sealed s.hs true))
    ((A j).charts.physical_clip s.hs) rfl hrad ha' hb' rfl hab

end Panels

/-- The two post-processing rates and the score ceiling on the installation
give a single cutoff for all forward windows of the rounded source. -/
theorem grid_covered {H₁ C₁ K₁ : ℝ}
    (hc : 0 < C₁) (cost : s.design.pair.scoreBound ≤ H₁) (rate : s.p.C ≤ C₁)
    (gates : ∀ j, ∃ a₀ b₀ : ℝ,
      ArchDecay.Within (W := (s.group.v j).F.W) ((s.panel j).T false) a₀ ∧
      ArchDecay.Within (W := (s.group.v j).F.W) ((s.panel j).T true) b₀ ∧ a₀ + b₀ ≤ PeriodBounds.signal k r * K₁) :
    ∀ l, ArchDecay.Covered (WireDecay.decay hc (H₁ + σ / 4) K₁) (PeriodBounds.signal k r)
      ((PassiveWindows.programs (grid₀).a perm) l).forward :=
  s.panel_grid_covered perm hn he p hσ s.panel hc cost rate gates

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
