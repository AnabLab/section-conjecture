import SectionConjecture.LogBound.PriceChange.MovingEntries
import SectionConjecture.LogBound.PriceChange.GateRate

/-!
# The two page prices before the terminal estimate

Trchoice 61–107, 371–425 and trcal 194–258. Take a tail for the original
ordered list of readings. Its lengths and jets are the issued ones, even
if their coefficients are read in a translated marking. The price of
the moving and scalar pages leaves the booked terminal allowance.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates PriceChange OperandSheets
open scoped Grid Alphabet Classical Topology

local instance replayPagesSky : InterpolationSystem := recovery.sky

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} {v : Moving ι k J α} {η : ℝ} (s : Program k η' J α)

    {A Y L : Type} [Finite A] [Fintype Y] [Field L] [NumberField L]
    (p : A → HRead v) (b : ∀ x, (p x).moving.Chart Y)
    (φ : L →+* qbar) (e : Y → ℕ+) (W : Y → ℝ) (ax ξ : Bool ↪ Y)

/-- The numerical part of the environment bound is independent of the
order and the release length. -/
theorem HRead.pair_allowance {m m' : Menu}
    (hm : v.prep.meal.menu = m) (hs : s.prep.meal.menu = m')
    {room terminal : ℝ} (ht : 1 ≤ terminal)
    (fits : 10 * gateAllowance m + 5 * gateAllowance m' + terminal ≤ room) :
    20 * DiagramBounds.size v.prep.pile + 10 * DiagramBounds.size s.prep.pile + 1 ≤ room := by
  rw [← hm, ← hs, gateAllowance_menu, gateAllowance_menu] at fits
  linarith only [ht, fits]

/-- One tail gives both entry prices, with the scalar and moving poles
on the axes of the same ordered list. -/
theorem HRead.pair_credits (hk : 1 < k) (he : 0 < η)
    {G S : ℝ} {length jets : B × Fin v.N → ℕ}
    (hG : 0 ≤ G) (charge : Wire.charge G η ≤ 1)
    (rate : ∀ z, ((30 * length z * (jets z + 1) : ℕ) : ℝ) * S ≤ G * k)
    (original : ∀ x, W = (b x).S ∧ (p x).ℓ.S false = W (ax false) ∧
      ∀ z, ((p x).r z).r.n = length z ∧ ((p x).r z).C = jets z)
    (cusp : W (ax false) = S)
    (axis : ∀ x, (b x).axis = ax) (order : ∀ x, e = (b x).e)
    (levels : ∀ y, 0 < W y)
    (mesh : e ∘ ξ = CompositeHeights.mesh s.P.e) (pitch : W (ξ false) = s.ℓ.S false)
    {M : ℕ} (fit : ModeEstimates.Fit k η' s.ℓ.S M)
    (cut : s.P.cutback s.d ≤ M) (hs : MarkedMesh.charge M η' ≤ 1) (j : ℕ) :
    ∀ᶠ i in atTop,
      HSlots.EntryCosts (fun x =>
        ((p x).moving.chartBudget η (b x) φ (j + 3) i).rename (Function.Embedding.refl _) e)
        W (ax false) k i j (20 * DiagramBounds.size v.prep.pile) ∧
      HSlots.EntryCosts (fun _ : A =>
        (s.scalarBudget φ (j + 3) i (s.P.cutback s.d)).rename ξ e)
        W (ξ false) k i j (10 * DiagramBounds.size s.prep.pile) := by
  have cost : ∀ x z, let w := (p x).r z
      ((30 * w.r.n * (w.C + 1) : ℕ) : ℝ) * (p x).ℓ.S false ≤ G * k := by
    intro x z
    obtain ⟨_, h, h'⟩ := original x
    dsimp only
    rw [h, cusp, (h' z).1, (h' z).2]
    exact rate z
  filter_upwards [HRead.pair_entries hk he hG charge j p cost s fit cut hs] with i hi
  exact hi b φ e W ax ξ axis order (fun x => (original x).1) (fun y => (levels y).le) mesh pitch

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
