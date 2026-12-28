import SectionConjecture.LogBound.PriceChange.GridSource
import SectionConjecture.LogBound.PriceChange.ChartObs

/-!
# Signed chart observations on the original cloud

Trmean 190–222 and trchoice 371–425. At the cloud index use the
actual grid bank and its two orders. The program comes from the
paid source at its arithmetic permutation, with the original signal.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.Panel

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open FullRows PlacementMean OperandLetters OperandSheets
open ArchOutput PriceRows SignedSamples RowLaws InternalSheets CostedLists
open LeafLinks LeafPlacement LeafTemplates BoundaryCosts.Physical
open scoped Alphabet Classical

local instance observedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {w : Regime} {k β ε : ℝ} {n d q l : ℕ} {g : Grouped w k d} [NeZero g.P]
    {z : UnitAddTorus (Fin d)} {Γ R : Type} {m m' : Menu} {t C K ζ : ℝ}
    {r : R → List ℝ} {fit : Fits (Sum.elim (pairSites k m m') r) t}
    {F : SignalTerms.Tree R} {hc : 0 < C} {hz : 0 < ζ} {hs : 0 < signal k l}
    {endpoint : Fin g.m → ℝ}
    (X : Γ → ℝ) (lift : Fin g.m → Γ)
    (panel : ∀ i, Panel (g.v i) z fit F q hc K hz l hs ε (X (lift i)) (endpoint i))
    (e : Fin n ≃ Fin g.n) (hn : 0 < n) (hε : 0 < ε)
    (hβ : ζ + C / √(2 ^ q) ≤ β)
    (he : Flags.rms endpoint ≤ (7 * ε / 128) * signal k l)

local notation "src₀" => Panel.marked X lift panel e hn hε hβ he

variable (i : ∀ j, (g.v j).ι)
    {P₀ : Parameters} {ρ : Type} {b : ℕ}
    (x : PriceRows.Arch P₀ b ρ) {M δ y : ℝ} {E : Envelope} {hk : 2 ≤ k}
    {J L : Type} [Fintype J] [Field L] [NumberField L]
    {depth : J → ℕ+} (ι : L →+* qbar) (S : J → ℝ) (s : GrowthBudget L depth)
    (slot : J ↪ Fin (P₀.ordinary + P₀.privateDim)) (wind : J → ℕ+) (shift : J → Circle)
    (u : ∀ a : Fin n, Columns.Charts.Units (panel (labels g e a).1).charts hs
      (i (labels g e a).1) J L)

variable (paid : (physicalBanks (g := g) (p := fun j => (panel j).f)
    (j := fun j => (panel j).j) (fun j => (panel j).charts) hs e i ι S s slot wind shift u).Fits
      hk b l (M + δ / (units hk b l).R) E)
    (p₀ : ℕ) [Fact p₀.Prime] (hδ : 0 < δ) (C₁ C₂ : ℝ) (hy : |y| ≤ M)
    (a : Fin n)

local notation "mark₀" => Prod.fst (labels g e a)
local notation "win₀" => Prod.snd (labels g e a)
local notation "day₀" => i (mark₀)

local notation "terms₀" => MarkedSource.roundedTerms src₀
  (marked_sealed_left X lift panel e hn hε hβ he)
  (marked_sealed_right X lift panel e hn hε hβ he)
  (marked_clip X lift panel e hn hε hβ he) p₀ δ
local notation "A₀" => Terms.A (terms₀ mark₀)
local notation "T₀" => Terms.T (terms₀ mark₀)
local notation "F₀" => gridRows (c := P₀) (paid.price false) p₀ hδ C₁ C₂ hy true
local notation "R₀" => gridRows (c := P₀) (paid.price false) p₀ hδ C₁ C₂ hy false
local notation "strike₀" => (signal k l * y)

set_option maxHeartbeats 400000 in
/-- Express the chart readings using the terms in the marked source. -/
private theorem on_terms
    (obs : Observations X lift panel e hn hε hβ he i x ι S s slot wind shift u paid
      p₀ hδ C₁ C₂ hy a) :
    (Nonempty (MinusWindow (A₀) (win₀) (strike₀) (day₀) (((F₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (A₀) (win₀) (T₀) (strike₀) (day₀) (((F₀).source P₀ true).values x a))) ∧
    (Nonempty (MinusWindow (Reverse.flipComplex (A₀)) (win₀) (strike₀) (day₀)
        (((R₀).source P₀ false).values x a)) ∧
      Nonempty (PlusWindow (Reverse.flipComplex (A₀)) (win₀) (fun d => T₀ (!d)) (strike₀) (day₀)
        (((R₀).source P₀ true).values x a))) :=
  obs

end
end SectionConjecture.LogBound.PriceChange.Panel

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

local instance cloudSampleSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance cloudRecentering : GlobalRecentering := GlobalRecentering.holds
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

open CostedLists PriceRows MarkedCatalogue Puiseux FullRows OperandSheets Groups

open LeafGates ArchOutput SignedSamples RowLaws InternalSheets

variable {c : Parameters} {σ : ℝ} (s : Installation v i r c.privateDim N X (σ / 4) ξ)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

local instance sampleSound : Presentation.Sound := Presentation.Sound.holds
attribute [local instance] Reverse.Arch.nonzero

section SignedCloud

open ValuedWindow
variable {rg : Regime} {κ : ℝ} {d n : ℕ}
    {q : ProductDisks.Grouped rg κ d} [NeZero q.P] {p : ∀ j, FinitePanels.Factors (q.v j)}
    {α : Type} {u v : Term α}

/-- Match both signs at one address before taking limits. -/
private theorem both (a : ∀ j, Terms u v (p j)) (e : Fin n ≃ Fin q.n)
    {U : Ultrafilter ℕ} {t : ℝ} (b : Bool → ℕ → Signed.Block n)
    (g : ∀ j, ℕ → (q.v j).ι) (hg : ∀ j, Tendsto (g j) U (q.v j).F.W.U)
    (hQ : ∀ j l, (a j).Q.mat l = 1)
    (event : ∀ᶠ l in U, ∀ f, let j := (labels q e f).1
      let w := (labels q e f).2
      let i := g j l
      let A := (a j).A
      let T := (a j).T
      ∃ x y z u : ℝ,
        ((b true l).source.minus f = x ∧ (b true l).source.plus f = y) ∧
        ((b false l).source.minus f = z ∧ (b false l).source.plus f = u) ∧
        ((Nonempty (MinusWindow A w t i x) ∧ Nonempty (PlusWindow A w T t i y)) ∧
          (Nonempty (MinusWindow (Reverse.flipComplex A) w t i z) ∧
           Nonempty (PlusWindow (Reverse.flipComplex A) w (fun c => T (!c)) t i u)))) :
    WindowPrice.Samples U (fun f => (programs a e f).forward) t (fun l => (b true l).source) ∧
    WindowPrice.Samples U (fun f => (programs a e f).backward) t (fun l => (b false l).source) := by
  have hall : ∀ᶠ l in U, ∀ f : Fin n,
         let j := (labels q e f).1
         let w := (labels q e f).2
         let i := g j l
         let A := (a j).A
         let T := (a j).T
         (Nonempty (MinusWindow A w t i ((b true l).source.minus f)) ∧
          Nonempty (PlusWindow A w T t i ((b true l).source.plus f))) ∧
         (Nonempty (MinusWindow (Reverse.flipComplex A) w t i ((b false l).source.minus f)) ∧
          Nonempty (PlusWindow (Reverse.flipComplex A) w (fun c => T (!c)) t i
            ((b false l).source.plus f))) := by
      refine event.mono fun l h f => ?_
      obtain ⟨x, y, z, u, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, obs⟩ := h f
      exact obs
  exact ⟨ArchOutput.Samples.forward a e g hg hQ (b := b true)
      (fun f => hall.mono fun _ z => (z f).1.1) (fun f => hall.mono fun _ z => (z f).1.2),
    ArchOutput.Samples.backward a e g hg hQ (b := b false)
      (fun f => hall.mono fun _ z => (z f).2.1) (fun f => hall.mono fun _ z => (z f).2.2)⟩

end SignedCloud

/-- Each installed marking uses the retained days of the original thermal sample. -/
theorem day_tendsto (j : Fin s.group.m) :
    Tendsto (fun l => s.day l j) U (s.group.v j).F.W.U := by
  change Tendsto τ U a.c.pod.b.U
  rw [a.filter]
  exact le_rfl

set_option maxHeartbeats 400000 in
/-- The two signed source bounds on the original cloud, for a fixed
grid order and the observations at that order. -/
def SignedGridSamples : Prop :=
  ∀ {Y K : Type} [Fintype Y] [Field K] [NumberField K]
    {N' : ℕ} (perm : Fin N' ≃ Fin N) (hn : 0 < N')
    (he : Flags.rms s.endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (p : ℕ) [Fact p.Prime] (hσ : 0 < σ)
    {ρ : Type} {M₀ y : ℝ} {E : Envelope}
    (b : ChartRoute v i Y K (c.ordinary + c.privateDim))
    (hy : |y| ≤ M₀) (D : Bool → ℕ → Signed.Block N'),
    let δ₀ := gridMargin k (σ / 4) (σ / 2) 0 r
    let hδ₀ := And.left (gridMargin_half hσ a.c.large 0 r)
    let run₀ := PassiveWindows.programs (s.gridSource perm hn he p hσ).a perm
    ∀ (_reads : ∀ᶠ l in U, ∃ (x : PriceRows.Arch c (τ l) ρ)
      (u : s.Terminal Y K l) (last : GrowthBudget K b.p)
      (paid : (s.chartBanks b l u perm last).Fits a.c.large (τ l) r
        (M₀ + δ₀ / (units a.c.large (τ l) r).R) E) (C₁ C₂ : ℝ),
      (∀ dir f, let rows := gridRows (c := c) (paid.price false) p hδ₀ C₁ C₂ hy dir
        (D dir l).source.minus f = (rows.source c false).values x f ∧
        (D dir l).source.plus f = (rows.source c true).values x f) ∧
      ∀ f, s.chart_observations perm hn he l x b u last paid p hδ₀ C₁ C₂ hy f),
    WindowPrice.Samples U (fun f => (run₀ f).forward)
        (PeriodBounds.signal k r * y) (fun l => (D true l).source) ∧
    WindowPrice.Samples U (fun f => (run₀ f).backward)
        (PeriodBounds.signal k r * y) (fun l => (D false l).source)

set_option maxHeartbeats 400000 in
/-- Both source inputs to the aligned trial comparisons. The
observations come from `scheduled_windows` at each raw position.
Only the equality to the actual signed blocks is needed at that index. -/
theorem grid_samples : s.SignedGridSamples := by
  intro Y K hY hK nf N' perm hn he p hp hσ ρ M₀ y E b hy D δ₀ hδ₀ run₀ reads
  let lift : Fin (count Γ m i) → Γ := fun j => (Plant.Readings.entry Γ m i j).1
  let original := Panel.marked (g := s.group) (endpoint := s.endpoint)
    X lift s.panel perm hn s.hξ s.p.close he
  let a' := original.roundedTerms
    (Panel.marked_sealed_left (g := s.group) (endpoint := s.endpoint) X lift
      s.panel perm hn s.hξ s.p.close he)
    (Panel.marked_sealed_right (g := s.group) (endpoint := s.endpoint) X lift
      s.panel perm hn s.hξ s.p.close he)
    (Panel.marked_clip (g := s.group) (endpoint := s.endpoint) X lift
      s.panel perm hn s.hξ s.p.close he)
    p δ₀
  refine both (q := s.group) (p := original.p) (U := U) (t := PeriodBounds.signal k r * y)
    a' perm D (fun j l => s.day l j) s.day_tendsto (fun _ _ => rfl) ?_
  exact reads.mono fun l data f =>
    data.elim fun x d => d.elim fun u d => d.elim fun last d =>
    d.elim fun paid d => d.elim fun C₁ d => d.elim fun C₂ d =>
    ⟨_, _, _, _, d.1 true f, d.1 false f,
      Panel.on_terms (g := s.group) (endpoint := s.endpoint) (hs := s.hs)
        (P₀ := c) (ρ := ρ) (b := τ l) (M := M₀) (δ := δ₀) (y := y) (E := E)
        (hk := a.c.large) (J := Y) (L := K) (depth := b.p)
        X lift s.panel perm hn s.hξ s.p.close he (s.day l) x b.φ b.S (s.chartPrice b l last)
        b.slot b.wind b.shift (fun t => s.chartBlocks b l u (labels s.group perm t).1)
        paid p hδ₀ C₁ C₂ hy f (d.2 f)⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
