import SectionConjecture.LogBound.PriceChange.ResetBlocks

/-!
# Paying for the reset at the issued day

Trmean 23–35 and 190–222. Evaluate the heat and size bounds for
the nominated layout, then reuse the scalar transport budget on the
whole changed last gate. The permutation has zero price.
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

local instance resetFitsSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance resetFitsRecentering : GlobalRecentering := GlobalRecentering.holds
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

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}

open LeafGates ArchOutput

variable (input : ∀ j, s.ResetDigits j) (b : ChartRoute v i Y K o)

set_option maxHeartbeats 400000 in
/-- Use the replacement digits for the heat bound at each marking.
The active register and the amplifier count are unchanged. -/
theorem reset_bank_bounds {B₀ : Envelope}
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F) :
    ∀ᶠ l in U, ∀ j,
      let day : (s.group.v j).ι := τ l
      let P := s.resetPanel input j
      ((P.charts.code s.hs).bank day).Heated (units a.c.large (τ l) r) B₀.F ∧
      P.j.SizedAt day (τ l) r s.dimension := by
  let : ∀ i, NeZero (Calendar.width s.orders r i) :=
    fun _ => ⟨(Calendar.positive s.orders).ne'⟩
  have tune := Calendar.tuned (w := a.c.pod.W.thermalScale) s.orders a.c.large one_pos r id
    (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick))
  have rate := mode_hasRate tune
    (.of_forall (congrFun (a.c.tick.trans (a.c.step.symm.trans s.d₀.step))))
  have hw := rate.warm (Calendar.dyadic s.orders r id)
  have hM := modes_ok a.c _ (mode_ok a.c tune) hw rate s.extra
  rw [← s.design_eq] at hl
  rw [Filter.eventually_all]
  intro j
  let P := s.resetPanel input j
  have h := seed_bank_bounds (a := a) (v := (v.pairAt i j).seed s.ha s.inner)
    (f := P.f) (j := P.j) (B := B₀) ((v.pairAt i j).sampling s.ha s.inner)
    s.cal s.hb (s.φ j) (s.D j) P.charts s.hs s.d₀ hl (mul_le_mul_of_nonneg_left ht s.positive.le)
    hM.2.2 (η' := (v.pairAt i j).η') rfl (s.jobs j s.b.n).1 (s.jobs j s.b.n).2
  exact h.mono fun _ hday => hday.2

set_option maxHeartbeats 400000 in
/-- Pay the motion on the actual digits and the two terminal units
with the same common price. -/
theorem resetBlocks_paid (l : ℕ) (u : s.Terminal Y K l) (last : GrowthBudget K b.p)
    (carry : ∀ j, last.Carries (u j)) (j : Fin (count Γ m i)) (pp : Fin s.group.P) :
    ((s.resetBlocks input b l u j).row pp).Paid (s.chartPrice b l last) := by
  have hu : (s.chartPrice b l last).Carries (u j) :=
    (carry j).up (GroupBudget.last_le _ _ last)
  have h : ((s.resetBase input b l u j).row pp).Paid (s.chartPrice b l last) := by
    refine (v.pairAt i j).chartUnits_paid s.ha s.inner s.cal s.hb (s.φ j) (s.D j)
      (s.hm j) (s.hm' j) (s.resetPanel input j).charts s.hs (s.day l j)
      (b.q j) (b.χ j) b.φ (u j)
      (b.he j) (b.he' j) (b.covers j).1 (b.cover.inputs j) (b.covers j).2 ?_ hu pp
    exact GroupBudget.merge_le
      (fun j => ((v.pairAt i j).chartBudget (b.q j) b.φ s.b.n (τ l)).rename
        (Function.Embedding.refl _) b.p)
      (fun j => ((v.pairAt i j).scalarBudget b.φ s.b.n (τ l)).rename (b.χ j) b.p) last j
  refine ⟨h.motion, fun dir => ?_⟩
  let p := s.resetPanel input j
  let c := s.group.v j
  let t := s.day l j
  exact FixedPorts.resetLast_carries c.X.toReg p.j.M.toReg c.Y.toReg t (s.group.P * c.w.m t)
    ⟨(ampR p.j.X s.p.q).toReg, ((p.charts.code s.hs).bank t).W.gen.portLayout,
      p.charts.leg s.hs t⟩ (s.resetChange input j t) (u j) hu dir

variable {N' : ℕ} (perm : Fin N' ≃ Fin N)

set_option maxHeartbeats 400000 in
/-- Choose the retained day before the terminal units. The original
envelope and scalar budget also pay for the moving reset. -/
theorem reset_fits {B₀ : Envelope} {R₀ M₀ : ℝ} (hn : 0 < N')
    (hl : ((s.p.design s.pick).pair.letters : ℝ) + 2 ≤ B₀.F) (ht : s.p.T ≤ B₀.F)
    (hm : (s.p.design s.pick).pair.scoreBound + M₀ ≤ B₀.F)
    (hD : 8 * s.dimension + 2 ≤ B₀.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ B₀.F) :
    ∀ᶠ l in U, ∀ (u : s.Terminal Y K l) (last : GrowthBudget K b.p),
      VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ →
      (∀ j, last.Carries (u j)) →
      (s.resetBanks input b l u perm last).Fits a.c.large (τ l) r M₀ B₀ := by
  have pit := s.chart_pit b allow
  filter_upwards [pit, s.reset_bank_bounds input hl ht] with l hp hb
  intro u last hent hu
  rw [← s.design_eq] at hl hm
  exact paid_physical (g := s.group) (p := fun j => (s.resetPanel input j).f)
    (j := fun j => (s.resetPanel input j).j) (fun j => (s.resetPanel input j).charts) s.hs perm (s.day l)
    b.φ b.S (s.chartPrice b l last) b.slot b.wind b.shift
    (fun a => s.resetBlocks input b l u (labels s.group perm a).1)
    a.c.large hn b.depth (hp last hent) hl hm hD hb
    (fun a => s.resetBlocks_paid input b l u last hu _ (labels s.group perm a).2)

set_option maxHeartbeats 400000 in
/-- Keep a common set of days for both operand readings and the
physical prices at the actual rounding allowance. -/
theorem reset_paid_readings {E : Envelope} {R₀ M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ + R₀ ≤ E.F)
    (fixed : ∀ j x y, (s.φ j).u.shift x (s.φ j).j = (s.φ j).u.shift y (s.φ j).j) :
    ∀ᶠ l in U, s.ResetReadsAt input b l ∧
      ∀ (u : s.Terminal Y K l) (last : GrowthBudget K b.p),
        VolumeComparison.tick (τ l) * (5 * last.pit b.S) ≤ PeriodBounds.signal k r * R₀ →
        (∀ j, last.Carries (u j)) →
        (s.resetBanks input b l u perm last).Fits a.c.large (τ l) r
          (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  rw [s.design_eq] at hl hm
  exact (s.resetBase_eval input b fixed).and (s.reset_fits input b perm hn hl ht hm hD allow)

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
