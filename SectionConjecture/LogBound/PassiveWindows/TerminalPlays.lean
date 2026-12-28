import SectionConjecture.LogBound.PassiveWindows.TurnCells
import SectionConjecture.LogBound.PassiveWindows.SourceCosts
import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings

/-!
# Simultaneous endpoint comparisons at the cast of the marked array

Trcal 449–495 and trchoice 425–438. Fix the unadorned scalar plays
before taking the finite intersection over requests, tests and marks.
The actual turns can depend on the cast.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds HodgeBounds.FourierGates HodgeBounds.RecoveryOrders Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags Flags.PhaseTests BoundaryCosts
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks PriceBounds Schanuel.ThermalPrice
open PassiveWindows FinitePanels
open OAI.AlgebraicGeometry.ZilberPink
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full Sampling.full Arena.Facts.holds

variable {k ε α : ℝ} {w : Regime}
  {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {Γ : Type} [Fintype Γ] {h d : ℕ} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ} {X : Request h d → Test → Γ → ℝ}
  {p : Plant a.c w α Γ m} (R : Readings a p e X ε)
  (δ : ℝ) (i : Request h d × Test) (j : Fin (count Γ m i))

set_option quotPrecheck false in
local notation "ord₀" => entry Γ m i j
set_option quotPrecheck false in
local notation "seed₀" => p.seed i.1 i.2 (ord₀).1 (ord₀).2
set_option quotPrecheck false in
local notation "target₀" => R.target i.1 i.2 (ord₀).1 (ord₀).2
set_option quotPrecheck false in
local notation "cell₀" c:max => Stable (Cell a.c.pod.W) (a.c.fuel.page c (seed₀).Y').post
set_option quotPrecheck false in
local notation "cast₀" => (fest p.I p.M).Cast

/-- A measurement on the scalar page, with the split and the
transported reference kept at the prescribed recenterings. -/
structure TerminalPlays where
  split : p.I.G (seed₀).Y'
  target : p.I.G (seed₀).Y'
  start : ∀ c : cast₀, Dome a.c.fuel.C a.c.fuel.Bin (a.c.fuel.page c.n (seed₀).Y')
  finish : ∀ c : cast₀, Dome a.c.fuel.C a.c.fuel.Bin (a.c.fuel.page c.n (seed₀).Y')
  playsStart : p.I.season.Plays split start
  playsFinish : p.I.season.Plays target finish
  margin : ℝ
  room : (dist (thaw p.I.G (seed₀).J' (seed₀).y') split +
    dist target (thaw p.I.G (seed₀).J (target₀))) /
      (ScaleCap.width * √(Real.log k)) + margin < 7 * ε / 128 - δ

variable {R δ i j}
set_option quotPrecheck false in
local notation "s₁" => fest p.I (seed₀).M'

/-- This condition on the cast precedes both choices of turned endpoint. -/
def TerminalPlays.Good (v : TerminalPlays R δ i j) (c : cast₀) : Prop :=
  ∀ n, c.n = n + 3 → ∀ x x' : cell₀ c.n,
    dist (v.start c).val.cell x + dist x' (v.finish c).val.cell ≤ v.margin * signal k n →
    dist ((s₁).target (seed₀).d' (seed₀).J' c (seed₀).y').cell
        (InitialMotions.placedCell (s₁) (seed₀).d' c.n x) +
      dist (InitialMotions.placedCell (s₁) (seed₀).d' c.n x')
        ((s₁).target (seed₀).d' (seed₀).J c (target₀)).cell ≤
      (7 * ε / 128 - δ) * signal k n

/-- Use this event together with the finite menu in `Readings.prepare`. -/
theorem terminal_plays (v : ∀ i j, TerminalPlays R δ i j) :
    ∀ᶠ c : cast₀ in p.I.season.L, ∀ i j, (v i j).Good c := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let s := p.seed i.1 i.2 (entry Γ m i j).1 (entry Γ m i j).2
  exact JointCast.scalar_walk_errors (fest p.I p.M) (fest p.I s.M') s.d'
    (heated p.I p.M) (one_lt_two.trans_le a.c.large)
    (v i j).playsStart (v i j).playsFinish (v i j).room

set_option quotPrecheck false in
local notation "atMark" l:max =>
  p.seed i.1 i.2 (entry Γ m i l).1 (entry Γ m i l).2
set_option quotPrecheck false in
local notation "stock" l:max => fest p.I (atMark l).M'
set_option quotPrecheck false in
local notation "endpoint" l:max o:max => (stock l).hall (atMark l).d' o

set_option maxHeartbeats 400000 in
private theorem terminal_each (c : (fest p.I p.M).Cast) (n : ℕ) (hc : c.n = n + 3) (v : ∀ j, TerminalPlays R δ i j)
    (good : ∀ j, (v j).Good c)
    (z y : ∀ j : Fin (count Γ m i), endpoint j c.n)
    (ends : ∀ j, let s := atMark j
      let l := entry Γ m i j
      z j = (stock j).target s.d' s.J' c s.y' ∧
      y j = (stock j).target s.d' s.J c (R.target i.1 i.2 l.1 l.2))
    {extra : ℕ} (x : ∀ j : Fin (count Γ m i), Fin (extra + 2) →
      Stable (Cell a.c.pod.W) (a.c.fuel.page c.n (atMark j).Y').post)
    (turns : ∀ j,
      dist ((v j).start c).val.cell (x j (Fin.last (extra + 1))) +
      dist (x j 0) ((v j).finish c).val.cell ≤ (v j).margin * signal k n) :
    ∀ j,
      dist (z j).cell (InitialMotions.placedCell (stock j) (atMark j).d' c.n (x j (Fin.last (extra + 1)))) +
      dist (InitialMotions.placedCell (stock j) (atMark j).d' c.n (x j 0)) (y j).cell ≤
      (7 * ε / 128 - δ) * signal k n := by
  intro j
  have est := good j n hc (x j (Fin.last (extra + 1))) (x j 0) (turns j)
  rw [← (ends j).1, ← (ends j).2] at est
  exact est

set_option maxHeartbeats 400000 in
/-- The two outside terms of `Installation.scheduled_allowance`.
The last and zeroth vertices are read at the original marking, before
padding by the window count. -/
theorem terminal_rms (c : (fest p.I p.M).Cast) (n : ℕ) (hc : c.n = n + 3) (v : ∀ j, TerminalPlays R δ i j)
    (good : ∀ j, (v j).Good c)
    (z y : ∀ j : Fin (count Γ m i), endpoint j c.n)
    (ends : ∀ j, let s := atMark j
      let l := entry Γ m i j
      z j = (stock j).target s.d' s.J' c s.y' ∧
      y j = (stock j).target s.d' s.J c (R.target i.1 i.2 l.1 l.2))
    {extra : ℕ} (x : ∀ j : Fin (count Γ m i), Fin (extra + 2) →
      Stable (Cell a.c.pod.W) (a.c.fuel.page c.n (atMark j).Y').post)
    (turns : ∀ j,
      dist ((v j).start c).val.cell (x j (Fin.last (extra + 1))) +
      dist (x j 0) ((v j).finish c).val.cell ≤ (v j).margin * signal k n) :
    Flags.rms (fun j =>
      dist (z j).cell (InitialMotions.placedCell (stock j) (atMark j).d' c.n (x j (Fin.last (extra + 1)))) +
      dist (InitialMotions.placedCell (stock j) (atMark j).d' c.n (x j 0)) (y j).cell) ≤
      (7 * ε / 128 - δ) * signal k n := by
  let := R.inhabited
  have bound := terminal_each c n hc v good z y ends x turns
  exact rms_le_uniform (count_pos Γ m i) (by
    intro j
    exact add_nonneg dist_nonneg dist_nonneg) bound

end
end SectionConjecture.LogBound.Plant.Readings
