import SectionConjecture.LogBound.PriceChange.ScheduledBanks

/-!
# A shared terminal budget for prescribed schedules

Trchoice 61–107 and Addendum Proposition 44. Charge one ordinary
ramp and a common bound per remaining step. Enlarging to this same
price on all markings retains the two ramp poles, and keeps a
literal split into the moving and Taylor charges.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open PadicSchanuel Polylogarithm TorusCovariance
open Equiv (Perm)

variable {Y K X : Type} [Field K] [NumberField K] {e : Y → ℕ+}

/-- One full ramp and at most the regular fare at each remaining step. -/
def sharedFare (extra : ℕ) (ramp regular : GrowthBudget K e) : GrowthBudget K e :=
  ramp.merge (regular.dilate extra)

/-- Repeated regular actions contribute no new poles. -/
theorem sharedFare_m (extra : ℕ) (ramp regular : GrowthBudget K e) (h : regular.m = 0) :
    (sharedFare extra ramp regular).m = ramp.m := by
  ext
  simp [sharedFare, h]

/-- Slopes take a maximum, independently of the length of the list. -/
theorem sharedFare_h (extra : ℕ) (ramp regular : GrowthBudget K e) :
    (sharedFare extra ramp regular).h = ramp.h ⊔ regular.h := rfl

/-- The majorant of a list of regular actions only needs one copy of its slopes. -/
private theorem regular_le (L : List (GrowthBudget K e)) (b : GrowthBudget K e)
    (h : ∀ w ∈ L, w ≤ b) :
    L.foldr GrowthBudget.merge 0 ≤ b.dilate L.length := by
  induction L with
  | nil => exact (b.dilate 0).nonneg
  | cons w L ih =>
    rw [List.foldr_cons, List.length_cons, Nat.add_comm, GrowthBudget.dilate_add,
      GrowthBudget.dilate_one]
    exact GrowthBudget.merge_mono (h w List.mem_cons_self)
      (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem extract (L R : List (GrowthBudget K e)) (t : GrowthBudget K e) :
    (L ++ t :: R).foldr GrowthBudget.merge 0 =
      t.merge ((L ++ R).foldr GrowthBudget.merge 0) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    simp only [List.cons_append, List.foldr_cons, ih, ← GrowthBudget.merge_assoc]
    rw [GrowthBudget.merge_comm w t]

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}
    [Fintype X] [DecidableEq X] (pc : GL s.Wire (ZMod n) →* Perm X)
    {q : Ordered μ o x} {E : Type} {D extra : ℕ}

attribute [local instance] Run.fin Run.dec

/-- The register extension and numbering of each step have zero cost. -/
theorem Path.cost_eq (q : Ordered μ o x) (a : Path.Parts X K e q) :
    (Path.compile pc q a).cost = (Path.costs q a).foldr GrowthBudget.merge 0 := by
  induction q with
  | start => rfl
  | add q _ _ _ _ _ _ _ ih =>
    simp only [Path.compile, Path.liftStep, Piece.prepend, Piece.relabel, Piece.mul,
      Path.costs, List.foldr_cons, ih]

omit [NeZero n] in
/-- Count the actual registers used by a nonempty scheduled path. -/
theorem Schedule.costs_length (l : Schedule E D q extra) (a : Path.Parts X K e q) :
    (Path.costs q a).length = extra + 1 := by
  induction l with
  | first => rfl
  | next t u ih => rw [Path.costs, List.length_cons, ih]

/-- A different position and a different actual ramp can be used
at every marking. Only the two majorants have to agree. -/
def Path.Covered (q : Ordered μ o x) (a : Path.Parts X K e q)
    (ramp regular : GrowthBudget K e) : Prop :=
  ∃ (t : GrowthBudget K e) (left right : List (GrowthBudget K e)),
    Path.costs q a = left ++ t :: right ∧ t ≤ ramp ∧ ∀ u ∈ left ++ right, u ≤ regular

/-- Separate the ramp and bound the two regular sublists together. -/
theorem Schedule.cost_le (l : Schedule E D q extra) (a : Path.Parts X K e q)
    {ramp regular : GrowthBudget K e} (h : Path.Covered q a ramp regular) :
    (Path.compile pc q a).cost ≤ sharedFare extra ramp regular := by
  obtain ⟨t, L, R, hc, ht, hr⟩ := h
  have he : (L ++ R).length = extra := by
    have hw := l.costs_length a
    rw [hc, List.length_append, List.length_cons, ← Nat.add_assoc] at hw
    exact (List.length_append).trans (Nat.succ.inj hw)
  rw [Path.cost_eq, hc, extract, sharedFare, ← he]
  exact GrowthBudget.merge_mono ht (regular_le _ _ hr)

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags VolumeComparison ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open BoundaryCosts.Physical Seating Arena SeedCompilation Transport Adapter
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith Flags.PhaseTests
open Plant.Readings (count count_pos)
open scoped Alphabet Classical Grid

local instance fareSky : InterpolationSystem := recovery.sky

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

open WindowErrors Volume OperandTests
open CostedLists PriceRows MarkedCatalogue FullRows OperandSheets ArchOutput
open ScalarSteps TerminalBudget PadicSchanuel TorusCovariance

variable (s : Installation v i r n N X β ξ)
    {Y K : Type} [Fintype Y] [Field K] [NumberField K] {o : ℕ}


namespace Scheduled

attribute [local instance] Scheduled.positive

variable {s} {l : ℕ} {j : Fin (count Γ m i)} {depth : Y → ℕ+}

/-- Payment criterion expressed only in the original step budgets. -/
abbrev Covered (d₀ : s.Scheduled l j K depth) (ramp regular : GrowthBudget K depth) : Prop :=
  TerminalBudget.Path.Covered d₀.path d₀.parts ramp regular

/-- Promote the paid reading to the common bank budget. -/
theorem carries (d₀ : s.Scheduled l j K depth) {p : Port Y K .arch}
    {ramp regular : GrowthBudget K depth} (h : d₀.Covered ramp regular) (hp : d₀.Reads p) :
    (sharedFare s.extra ramp regular).Carries d₀.piece.unit :=
  (d₀.paid hp).paid.up (Schedule.cost_le d₀.action d₀.plan d₀.parts h)

end Scheduled

variable {N' : ℕ} (perm : Fin N' ≃ Fin N)

set_option maxHeartbeats 400000 in
/-- Retain the actual bank with the merged price. Giving the same
majorant to each marking makes their supremum exactly that price,
so the bank budget still has the split used for the offset estimates. -/
theorem shared_banks [DecidableEq Y] (b : ChartRoute v i Y K (o + n))
    {E : Envelope} {M₀ δ : ℝ} (hn : 0 < N')
    (hl : (s.design.pair.letters : ℝ) + 2 ≤ E.F) (ht : s.p.T ≤ E.F)
    (hm : s.design.pair.scoreBound + (M₀ + δ / PeriodBounds.signal k r) ≤ E.F)
    (hD : 8 * s.dimension + 2 ≤ E.F)
    (x y : Y) (allow : 10 * gateAllowance s.m₀ + 5 * gateAllowance s.m₁ +
      60 * (b.S x + b.S y) / k ^ 9 ≤ E.F)
    {σ : qbar →+* ℂ} {z : UnitAddTorus (Fin o)} (slots : s.AtChartSlots b σ z) :
    ∀ᶠ l in U, s.ChartReadsAt b l ∧
      ∀ (d₀ : ∀ j, s.Scheduled l j K b.p) (ramp regular : GrowthBudget K b.p),
        ramp.m ≤ axes b.p x y (1 + 3 * Calendar.width s.orders r (τ l)) →
        regular.m = 0 → (∀ j, (d₀ j).Covered ramp regular) →
        (∀ j, (d₀ j).Reads (b.port z s.z σ)) →
        (s.chartBanks b l (s.scheduledUnits d₀) perm (sharedFare s.extra ramp regular)).Fits
          a.c.large (τ l) r (M₀ + δ / (units a.c.large (τ l) r).R) E := by
  filter_upwards [s.ramp_readings b perm (M₀ := M₀) (δ := δ) hn hl ht hm hD x y allow slots.fixed]
    with l h
  refine ⟨h.1, fun d₀ ramp regular ht hr hc hp => ?_⟩
  have hf := h.2 (s.scheduledUnits d₀) (fun _ => sharedFare s.extra ramp regular)
    (fun j => (d₀ j).carries (hc j) (hp j)) (fun _ => (sharedFare_m _ _ _ hr).trans_le ht)
  have ne : (Finset.univ : Finset (Fin (count Γ m i))).Nonempty :=
    ⟨⟨0, count_pos Γ m i⟩, Finset.mem_univ _⟩
  rw [Finset.sup_const ne] at hf
  exact hf

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
