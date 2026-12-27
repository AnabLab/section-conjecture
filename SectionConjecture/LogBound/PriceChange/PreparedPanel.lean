import SectionConjecture.LogBound.PriceChange.SelectedCharts

/-!
# Installing a prepared cast on its actual calendar

Trchoice 348–425 and trmark 269–273. Use the digit instructions
of the prescribed reference at the private phases of the paid book.
The installation keeps its original endpoints and permutation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Plant.Readings
noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Schanuel.ThermalPrice Construction JointPlan Flags BoundaryCosts
open ProductDisks PriceBounds PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

variable {h d : ℕ} {w : Regime} {n : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}

open Volume SectionConjecture.LogBound.Sampling Planning RowLaws Hubs RecoveredTables JointInputs

variable {Bm : Model} {q N i p : ℕ} [Fact p.Prime] {v : RowLaws.Batch Bm h N q}
  {sel : ℕ → ℕ} {u : (v.stage.T.retain sel).experiment.Outcome}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {k : ℕ → ℕ} {σ B : ℝ}
  {X : Request h d → Test → Γ i → ℝ}
  {T : ∀ l, Thermal (VolumeComparison.tick ((sel ∘ u.index) l))}
  {a : ThermalSamples.Sample (((k i) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) T}
  [a.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {Z : Type} {E : Z → Type} [∀ z, Fintype (E z)]
  {ι : ∀ z, E z → Type} [∀ z y, Finite (ι z y)]
  {η J G : ℝ} {M : Z → ℕ} {entry₀ : ∀ ν j, Γ i → Fin (n ν j) → Z}

open SeedEstimates.ArchSlice BoundaryCosts.Physical MeasuredFlags

open Schanuel Presentation Circuit CAT Window
open LeafPlacement LeafTemplates ScalarSteps PriceChange
open Grid (ScaleCap)
open Arith PeriodBounds.ExactCosts


variable (V : MarkedArray a ι w η J
    (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)) e G M entry₀)
  (ha : 0 < (Book.accuracy (PassiveWindows.allowance σ B / 4 / 2) (5 * Request.count h d)))
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ,
    ‖z‖ ≤ Real.exp (-w.C * (((k i) ^ 2 : ℕ) : ℝ)) → z ∈ specDom ((((k i) ^ 2 : ℕ) : ℝ) ^ β))
  [Nonempty (Γ i)]
  {m : ℕ} {Y : Type}
  {alt : Request h d → Y} {len : ℕ → Request h d → Y → ℕ}
  (R : Readings a (V.issue ha inner) e X (PassiveWindows.allowance σ B))
  (s : Positions (w := w) (k := k) (Γ := Γ) (n := n) (a := a) (u := u) (e := e) m alt len)
  (b : Charts (a := a) (u := u) (k := k) (Γ := Γ) (i := i) (σ := σ) (B := B)
    (n := n) (w := w) (p₀ := V.issue ha inner) (m := m))
  (φ : ∀ c, Fin (count (Γ i) n c) → Physical.Phases v.stage.B.d)
  (hp : Prepared (u := u) (a := a) (Γ := Γ) (k := k) (i := i) (σ := σ) (B := B)
    (p₀ := V.issue ha inner) R s b)
  (c : Request h d × Test)

local notation "A₀" => prepared_array V ha inner R s b φ hp c

variable {E : ℕ} (jobs : V.JobsWithin c E)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (j₀ : ℕ)
    {L : ℕ} (orders : SharedOrders (((k i) ^ 2 : ℕ) : ℝ) L) (extra : ℕ)
    (gate :
      let H := transportModes a.c orders m extra
      ∀ j, H.post ◇ ((groups R s b φ c).v j).Y.post ⇝ H.post ◇ ((groups R s b φ c).v j).Y.post)
    (input : PairPlan.Input)
    (hm : ∀ j, ((V.pairAt c) j).moving.prep.meal.menu = input.moving)
    (hm' : ∀ j, ((V.pairAt c) j).scalar.prep.meal.menu = input.scalar)
    (hl : ∀ j, ((V.pairAt c) j).moving.prep.anc.form = input.left)
    (hr : ∀ j, ((V.pairAt c) j).scalar.prep.anc.form = input.right)
    {depth time : ℕ} {W : Fin (count (Γ i) n c) → Type} [∀ j, PeriodBounds.Alphabet (W j)]
    [∀ j, AddCommGroup (W j)] {x y : ∀ j, a.c.fuel.A (W j)}
    (link : ∀ j, Link (((V.pairAt c) j).seed ha inner) (x j) (PassiveWindows.allowance σ B))
    (chart : ∀ j, FlagMetric.RayCharts (W j))
    (level : ∀ j, (chart j).depth = PairPlan.rayDepth depth c.2)
    (ray : ∀ j, (chart j).ray a.c.fuel.A ScaleCap.l (time * ScaleCap.width) = y j)
    (expr : ∀ j, let r := entry (Γ i) n c j
      (R.test c.1 c.2 r.1 r.2).expr =
        .perm (link j).e.toEquiv ((chart j).expr J (time * ScaleCap.width)))
    {I : Type} {costs : I → List ℝ}
    (plan : PairPlan input.moving input.scalar costs E E (σ / 2)) (pick : I)
    (cost : costs pick = input.widths depth time J c.2 ())

set_option maxHeartbeats 400000 in
/-- Use the exact installed references supplied by the selected cast.
The angle can vary with the successful phase. No chart or expression
is chosen after receiving this angle. -/
def preparedPanel :
    MarkedArray.Installation V c m v.stage.B.d (s.L c.1 (alt c.1))
      (X c.1 c.2) (σ / 2) (PassiveWindows.allowance σ B) := by
  refine MarkedArray.Installation.ofReference V ha inner c (s.V c) b.height (φ c)
    (b.disks c) (s.order c) (A₀).choose jobs d₀ (signal_pos (one_lt_two.trans_le a.c.large) m)
    (angle v.stage.setup sel u j₀) R.tolerance orders extra gate input hm hm' hl hr
    link chart level ray ?_ plan pick cost
  intro j
  exact ((A₀).choose_spec j).1.trans (congrArg
    (JointCast.warm (fest a.c.fuel.ink (V.issue ha inner).M)
      (fest a.c.fuel.ink (((V.pairAt c) j).seed ha inner).M')
      (((V.pairAt c) j).seed ha inner).d (((V.pairAt c) j).seed ha inner).d' b.cast.n) (expr j))

local notation "panel₀" => preparedPanel V ha inner R s b φ hp c jobs d₀ j₀ orders extra
  gate input hm hm' hl hr link chart level ray expr plan pick cost

/-- The template at unit scale, and the actual group at the successful
phase, are determined by the original input. -/
theorem preparedPanel_spec :
    (panel₀).design = plan.design pick ∧ (panel₀).group = groups R s b φ c ∧
    (panel₀).z = angle v.stage.setup sel u j₀ ∧ (panel₀).order = s.order c :=
  ⟨(panel₀).design_eq, rfl, rfl, rfl⟩


/-- The source input of `of_signed` at the unpadded length. Use the
same private phases as the receiver comparison. -/
def preparedSource (perm : Equiv.Perm (Fin (s.L c.1 (alt c.1))))
    (he : Flags.rms (panel₀).endpoint ≤ 7 * PassiveWindows.allowance σ B / 128 *
      PeriodBounds.signal (((k i) ^ 2 : ℕ) : ℝ) m) :
    MarkedSource (groups R s b φ c) m (angle v.stage.setup sel u j₀) (X c.1 c.2)
      ((panel₀).prices perm (s.positive c.1 (alt c.1))) (σ / 2) (PassiveWindows.allowance σ B) :=
  ((panel₀).source perm (s.positive c.1 (alt c.1)) he).val

/-- The two source alignment requirements on the original book.
Take one permutation for the ordinary four and another at H. -/
theorem preparedSource_spec (perm : Equiv.Perm (Fin (s.L c.1 (alt c.1))))
    (he : Flags.rms (panel₀).endpoint ≤ 7 * PassiveWindows.allowance σ B / 128 *
      PeriodBounds.signal (((k i) ^ 2 : ℕ) : ℝ) m) :
    let src := preparedSource V ha inner R s b φ hp c jobs d₀ j₀ orders extra
      gate input hm hm' hl hr link chart level ray expr plan pick cost perm he
    src.e = perm ∧ ∀ j, src.lift j = (entry (Γ i) n c j).1 :=
  ⟨(panel₀).source_order perm (s.positive c.1 (alt c.1)) he, (panel₀).source_label perm (s.positive c.1 (alt c.1)) he⟩

end
end SectionConjecture.LogBound.Plant.Readings
