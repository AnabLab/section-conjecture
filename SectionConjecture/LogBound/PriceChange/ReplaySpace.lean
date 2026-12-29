import SectionConjecture.LogBound.PriceChange.PagePrice
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.TerminalIssue
import SectionConjecture.LogBound.OperandCosts.FixedGrid

/-!
# Space for the two replays of the H plan

Trmean 190–222 and trchoice 371–425. Keep the actual label of the
selected plan and its entire menu. At every sufficiently large raw
length one calendar and one layout can then be used for both lists.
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

local instance replaySpaceSky : InterpolationSystem := recovery.sky

variable {k : ℝ} {L : ℕ} (o : SharedOrders k L) (j : ℕ)

/-- The first step and one step per pure coordinate occupy one mode
each, including when there are no pure coordinates. -/
theorem issued_width (extra n : ℕ) :
    Fintype.card ((issuedModes o j extra) n) = Calendar.width o j n ^ (extra + 1) := by
  induction extra with
  | zero =>
    change Fintype.card (Fin (Calendar.width o j n)) = _
    rw [Fintype.card_fin, pow_one]
  | succ m ih =>
    change Fintype.card (Fin (Calendar.width o j n) × (issuedModes o j m) n) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih]
    exact (pow_succ' _ _).symm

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

set_option maxHeartbeats 400000 in
/-- Reserve the quarter tolerance for the actual unscaled design. The
fixed margin is expressed in calendar units only at the final step. -/
theorem replay_env
    (hx : Crew VolumeComparison.tick atTop k (signal k (j + 3)) D (pageX))
    (hy : Crew VolumeComparison.tick atTop k (signal k (j + 3)) D (pageY))
    (hp : p.Bounds T₀ N) (hN : (N : ℝ) ≤ E.F) (hroom : (m₀ : ℝ) + 2 ≤ E.F)
    (hl : (p.design pick).pair.letters ≤ m₀)
    (hm : (p.design pick).pair.scoreBound + (cap + δ / 4) ≤ E.F) :
    ∀ᶠ b in atTop,
      ∀ (A : DigitLayout (pageX) (modes₀) (pageY) (pairSites k m m')
          (fun l => (r l).map (k * ·)))
        (hw : ((pageX).prod ((modes₀).prod (pageY))).Dyadic),
        HSlots.EnvFits (hBank v η s (j + 3) (modes₀) ((sched₀).window b)
          (fun i => ((sched₀).size i : ℕ)) (fit₀) (.leaf pick) p.q p.hc p.K p.hz A hw b)
          hk b j (cap + Placements.fixedMargin k δ j / (units hk b j).R) m₀ E := by
  have hd : (d₀) = p.design pick :=
    p.scaled (zero_lt_one.trans (one_lt_two.trans_le hk)) pick
  have h₁ : (d₀).pair.letters ≤ m₀ := by rw [hd]; exact hl
  have h₂ : (d₀).pair.scoreBound + (cap + δ / 4) ≤ E.F := by rw [hd]; exact hm
  filter_upwards [eventually_env hk o extra hx hy (issued_width o j extra)
    (k ^ e) w.lo w.hi p hp hN hroom (cap + δ / 4), cal.due j] with b hs hb A hw
  rw [Placements.fixedMargin_units hk b j]
  exact hs ((sched₀).window b) (fun i => ((sched₀).size i : ℕ)) hb (d₀) rfl h₁ h₂
    (fun l => (A.digits l).padded) (fun l => (A.digits l).config hw)
    (fun l => (A.digits l).order)

end PriceChange.FixedPorts
end
end SectionConjecture.LogBound
