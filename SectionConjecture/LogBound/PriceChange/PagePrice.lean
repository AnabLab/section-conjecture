import SectionConjecture.LogBound.PriceChange.FixedPrice
import SectionConjecture.LogBound.PriceChange.ArithmeticWindow
import SectionConjecture.LogBound.PriceBounds.WindowCalendar

/-!
# The issue date for a single prescribed H panel

Trmean 37–88 and Proof-PrescribedRows §§3–5. Obtain the two page
rates directly from the invoices, without a sampled gate evaluation.
Use the raw window schedule at both the chosen day and the given
replica to construct the bank of the scalar and moving preparations.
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

namespace SeedEstimates.Budget

variable [Digit] [OriginalSpaceLaws] {B : Type} [Fintype B] {ι : B → Type}
    [∀ z, Finite (ι z)] {N : ℕ} {T J A ε : ℝ} (v : Budget ι N T J A ε)

/-- The bound is fixed at the invoice, before k or any choice of a
particular page, melody or replica. This is the crew part of render_form. -/
theorem invoice_crew :
    ∀ᶠ D : ℕ in atTop, ∀ {k : ℝ} {R : B → ℕ → Type} {p : Plan R N}
      {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {m : SampleProduct ι R Y},
      Ready k m p → ∀ (η : ℝ) (n : ℕ), Capacity (counter k (melodies k η) n) n →
      let d := v.invoice.order k m p
      Crew VolumeComparison.tick atTop k (signal k n) D
        ((counter k (melodies k η) n).table (Y × d.W) d.pile) := by
  filter_upwards [DiagramBounds.eventually_large v.invoice.recipe J 0 v.invoice.budget]
    with D hd
  intro k R p Y _ _ m hr η n hc
  obtain ⟨hr', hw⟩ := v.issued.sign _ _ _ hr
  rw [← hr'] at hd
  obtain ⟨_, _, _, _, cap⟩ := hd
  refine ((hc.page _ hw).prod (crew_modes _ hc.mode (v.invoice.order k m p).pile)).mono ?_
  rw [mul_one]
  exact cap

end SeedEstimates.Budget

namespace PriceChange.FixedPorts

open SeedEstimates SeedEstimates.ArchSlice
open scoped Grid

local instance calendarPriceSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J ε η' β T₀ e M : ℝ} {E : Envelope} {D j L N m₀ : ℕ}
    {w : Regime} {m m' : Menu} {r : Unit → List ℝ}
    (v : Moving ι k J ε) (η : ℝ) (s : Program k η' J ε)
    (o : SharedOrders k L) (extra : ℕ) (Z : Reg ℕ)
    (cal : WindowCalendar w k e) (hk : 2 ≤ k)
    (p : PairPlan m m' r D D β)

local notation "pageX" => v.page η (j + 3)
local notation "pageY" => scalarPage s (j + 3)
local notation "fit₀" => scaled_pair_fits p.fit (zero_lt_one.trans (one_lt_two.trans_le hk))
local notation "d₀" => pairDesign (fit₀) (SignalTerms.Tree.leaf ()) p.q p.hc p.K p.hz
local notation "schedule" => cal.raw j

/-- The bank for one design and layout at the *raw* calendar width. -/
def calendarBank (j : ℕ)
    (A : DigitLayout (v.page η (j + 3)) Z (scalarPage s (j + 3)) (pairSites k m m')
      (fun l => (r l).map (k * ·)))
    (hw : ((v.page η (j + 3)).prod (Z.prod (scalarPage s (j + 3)))).Dyadic)
    (b : ℕ) : HSlots.WindowBank (d₀) ((cal.raw j).window b) :=
  issuedBank (v.page η (j + 3)) Z (scalarPage s (j + 3)) ((cal.raw j).window b)
    (fun i => ((cal.raw j).size i : ℕ)) (d₀)
    (fun l => (A.digits l).padded) (fun l => (A.digits l).config hw)
    (fun l => (A.digits l).order) b (k * p.T) (VolumeComparison.tick b)

/-- The raw-day start is uniform over all layouts for this pair of pages.
For the two crews use invoice_crew, or the .crew projections of the two
job formats in JobsWithin at j + 3. -/
theorem calendar_env
    (hx : Crew VolumeComparison.tick atTop k (signal k (j + 3)) D (pageX))
    (hy : Crew VolumeComparison.tick atTop k (signal k (j + 3)) D (pageY))
    (hz : ∀ i, Fintype.card (Z i) = ScalarSteps.Calendar.width o j i ^ (extra + 1))
    (hp : p.Bounds T₀ N) (hN : (N : ℝ) ≤ E.F) (hroom : (m₀ : ℝ) + 2 ≤ E.F)
    (hl : (p.design ()).pair.letters ≤ m₀) (hm : (p.design ()).pair.scoreBound + M ≤ E.F) :
    ∃ start : ℕ, ∀ b ≥ start,
      ∀ (A : DigitLayout (pageX) Z (pageY) (pairSites k m m') (fun l => (r l).map (k * ·)))
        (hw : ((pageX).prod (Z.prod (pageY))).Dyadic),
        HSlots.EnvFits (calendarBank v η s Z cal hk p j A hw b) hk b j M m₀ E := by
  have hd : (d₀) = p.design () :=
    p.scaled (zero_lt_one.trans (one_lt_two.trans_le hk)) ()
  have h₁ : (d₀).pair.letters ≤ m₀ := by rw [hd]; exact hl
  have h₂ : (d₀).pair.scoreBound + M ≤ E.F := by rw [hd]; exact hm
  apply eventually_atTop.1
  filter_upwards [eventually_env hk o extra hx hy hz (k ^ e) w.lo w.hi p hp hN hroom M,
    cal.due j] with b hs hb A hw
  exact hs ((schedule).window b) (fun i => ((schedule).size i : ℕ)) hb (d₀) rfl h₁ h₂
    (fun l => (A.digits l).padded) (fun l => (A.digits l).config hw)
    (fun l => (A.digits l).order)

end PriceChange.FixedPorts
end
end SectionConjecture.LogBound
