import SectionConjecture.LogBound.PriceChange.CrewBill
import SectionConjecture.LogBound.PriceChange.ReplayBinary
import SectionConjecture.LogBound.PriceChange.ReplayDigits
import SectionConjecture.LogBound.PriceChange.ReplaySpace

/-!
# One digit layout and one price ceiling for the two lists

Trchoice 61–107 and 371–425, trcal 194–258. The two page budgets, the
picked width and the score estimate concern the original entry. The
two preparations use those budgets with the same raw calendar.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Filter OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation
open Circuit CAT Window VolumeComparison HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Seating Arena SeedCompilation Transport
open Construction BoundaryCosts Schanuel.ThermalPrice PriceBounds
open LeafPlacement LeafTemplates PriceRows OperandLetters OperandSheets CostedLists
open scoped Classical Alphabet

namespace PriceChange.FixedPorts

open SeedEstimates SeedEstimates.ArchSlice TorusLevels.PricePlan
open ScalarSteps
open scoped Grid

local instance issuedLayoutSky : InterpolationSystem := recovery.sky

variable {k : ℝ} {L : ℕ} (o : SharedOrders k L) (j : ℕ)

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {J ε η' β T₀ e cap δ : ℝ} {E : Envelope} {D N m₀ : ℕ}
    {w : Regime} {m m' : Menu} {R : Type} {r : R → List ℝ}
    (v : Moving ι k J ε) (η : ℝ) (s : Program k η' J ε)
    (extra : ℕ) (cal : WindowCalendar w k e) (hk : 2 ≤ k)
    (p : PairPlan m m' r D D β) (pick : R)

local notation "pageX" => v.page η (j + 3)
local notation "pageY" => scalarPage s (j + 3)
local notation "modes₀" => issuedModes o j extra
local notation "fit₀" => scaled_pair_fits p.fit (zero_lt_one.trans (one_lt_two.trans_le hk))
local notation "d₀" => pairDesign (fit₀) (SignalTerms.Tree.leaf pick) p.q p.hc p.K p.hz
local notation "sched₀" => cal.raw j

open Groups JointPlan Flags
attribute [local instance] Sampling.full

set_option maxHeartbeats 400000 in
/-- Take one scaled layout at this replica. The resulting H space
estimate holds eventually on all lengths for both readings. -/
theorem issued_layout
    (hx : Ready k v.m v.p) (hy : Ready k s.m s.p)
    {r₁ r₂ : Recipe} {c₁ c₂ : ℝ}
    (ex : v.budget.invoice.recipe = r₁) (fx : v.budget.invoice.budget ≤ c₁)
    (ey : s.budget.invoice.recipe = r₂) (fy : s.budget.invoice.budget ≤ c₂)
    (bx : c₁ + DiagramBounds.size r₁.pile ≤ (D : ℝ))
    (by₁ : c₂ + DiagramBounds.size r₂.pile ≤ (D : ℝ))
    (hp : p.Bounds T₀ N) (hN : (N : ℝ) ≤ E.F) (hroom : (m₀ : ℝ) + 2 ≤ E.F)
    (hl : (p.design pick).pair.letters ≤ m₀)
    (hm : (p.design pick).pair.scoreBound + (cap + δ / 4) ≤ E.F)
    (mx : v.prep.meal.menu = m) (my : s.prep.meal.menu = m')
    {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z] (axes : Z ≃ v.Y × s.Y)
    (ray : FlagMetric.RayCharts Z) (time : ℕ) {k₀ : ℕ}
    {left right : ResidueForm} (depth : ray.depth = 1)
    (u : v.prep.anc.form = left) (u' : s.prep.anc.form = right)
    (width : r pick = (PairPlan.Input.mk m m' left right).widths k₀ time J .H ()) :
    ∃ (A : DigitLayout (pageX) (modes₀) (pageY) (pairSites k m m')
        (fun l => (r l).map (k * ·)))
      (hw : ((pageX).prod ((modes₀).prod (pageY))).Dyadic),
      ReplayDigits v η s mx my axes ray time pick (.leaf pick) A ∧
      ∀ᶠ b in atTop,
        HSlots.EnvFits (hBank v η s (j + 3) (modes₀) ((sched₀).window b)
          (fun i => ((sched₀).size i : ℕ)) (fit₀) (.leaf pick) p.q p.hc p.K p.hz A hw b)
          hk b j (cap + Placements.fixedMargin k δ j / (units hk b j).R) m₀ E := by
  have cx := v.budget.crew_of_bill hx η (j + 3)
    (capacity Stave.holds.choir hk η _) ex fx bx
  have cy := s.budget.crew_of_bill hy η' (j + 3)
    (capacity Stave.holds.choir hk η' _) ey fy by₁
  obtain ⟨A, ha⟩ := replay_digits v η s mx my axes ray time pick
    (zero_lt_one.trans (one_lt_two.trans_le hk)) depth u u' p.fit width (j + 3) (modes₀)
  have hw : ((pageX).prod ((modes₀).prod (pageY))).Dyadic :=
    binary_replica o j extra η η' (j + 3) (v.Y × v.prep.W) (s.Y × s.prep.W)
      v.prep.pile s.prep.pile
  refine ⟨A, hw, ha, ?_⟩
  filter_upwards [replay_env o j v η s extra cal hk p pick cx cy hp hN hroom hl hm]
    with b h
  exact h A hw

end PriceChange.FixedPorts
end
end SectionConjecture.LogBound
