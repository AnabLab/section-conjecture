import SectionConjecture.LogBound.PriceChange.ArrayGroup
import SectionConjecture.LogBound.PriceChange.RegisterSize

/-!
# Bank estimates for a whole marked group

Trmean 37–88. Apply the format and heat bounds to the same
array used in the joint geometric comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray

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

local instance arrayBankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical



open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance bankRecentering : GlobalRecentering := GlobalRecentering.holds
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
    (v : MarkedArray a ι w η J α e G M entry)
    (ha : 0 < α)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    (i : Request h d × Test)

open Plant.Readings (count count_pos)

local notation "entries" => Plant.Readings.entry Γ m i

variable {r n : ℕ} (cal : WindowCalendar w k (e i.1 i.2))
    {b : (fest a.c.fuel.ink (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Fin (count Γ m i) → Phases n)
    (D : ∀ j, ((v.pairAt i j).seed ha inner).Disk b)
    {N : ℕ} (order : Fin N ≃ Fin (count Γ m i) × Fin (a.priceBoard cal r).board.P)

local notation "group₀" => arrayGroup v ha inner i cal hb φ D order

variable {X : Γ → ℝ} {ξ : ℝ}
    (A : ∀ j, Installed ((v.arrayGroup ha inner i cal hb φ D order).v j)
      r ξ (X (Plant.Readings.entry Γ m i j).1))
    {m₀ m₁ : Menu} {R : Type} {u : R → List ℝ} {t C ζ : ℝ}
    (fit : Fits (Sum.elim (pairSites k m₀ m₁) u) t)
    (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    {R₀ : Roof qbar Set.univ} (d₀ : ThermalSamples.Companion R₀ a)
    (hs : 0 < PeriodBounds.signal k r)

    (z : UnitAddTorus (Fin n)) (hξ : 0 < ξ)
    (hm : ∀ j, (v.pairAt i j).moving.prep.meal.menu = m₀)
    (hm' : ∀ j, (v.pairAt i j).scalar.prep.meal.menu = m₁)
    (pick : R) {L : ℕ} (orders : SharedOrders k L) (extra : ℕ)
    (inputs : ∀ j, PanelDigits (v.pairAt i j) ha inner cal hb (φ j) (D j)
      (hm j) (hm' j) u pick (transportModes a.c orders r extra) (A j))
    {E E' : ℕ} (hE : ∀ j, (job (v.pairAt i j).moving.ℓ (v.pairAt i j).move.gates
      (v.pairAt i j).moving.prep (v.pairAt i j).moving.q J (v.pairAt i j).moving.t b.n).Form k b.n E)
    (hE' : ∀ j, (job (v.pairAt i j).scalar.ℓ (v.pairAt i j).scalar.gates
      (v.pairAt i j).scalar.prep (v.pairAt i j).scalar.q J (v.pairAt i j).scalar.t b.n).Form k b.n E')
    (hC : rateConstant k t (E + E') = C) (hK : gateAllowance m₀ + gateAllowance m₁ ≤ K)

local notation "panels" => arrayPanels v ha inner i cal hb φ D order A fit q hc K hz d₀ hs
  z hξ hm hm' pick orders extra inputs hE hE' hC hK

open CostedLists PriceRows MarkedCatalogue

set_option maxHeartbeats 400000 in
/-- The same retained samples suffice for the clock, heat and dimension
bounds of every bank in the group. No condition on the value of the
final scalar gate is needed here. -/
theorem array_bank_bounds {B₀ : Envelope}
    (hl : ((pairDesign fit (.leaf pick) q hc K hz).pair.letters : ℝ) + 2 ≤ B₀.F)
    (ht : t ≤ k * B₀.F) :
    letI : NeZero (group₀).P := inferInstanceAs (NeZero (a.priceBoard cal r).board.P)
    let H := transportModes a.c orders r extra
    ∀ g : ∀ j, H.post ◇ ((group₀).v j).Y.post ⇝ H.post ◇ ((group₀).v j).Y.post,
      ∀ᶠ l in U, ∀ j,
        let day : ((group₀).v j).ι := τ l
        let P := (panels) g j
        ((group₀).v j).F.W.eps day ≤ VolumeComparison.tick (τ l) ∧
        ((P.charts.code hs).bank day).Heated (units a.c.large (τ l) r) B₀.F ∧
        P.j.SizedAt day (τ l) r (((1 + 2 ^ q) * (E + E') : ℕ) + 1 : ℝ) := by
  let : ∀ i, NeZero (Calendar.width orders r i) := fun _ => ⟨(Calendar.positive orders).ne'⟩
  have tune := Calendar.tuned (w := a.c.pod.W.thermalScale) orders a.c.large one_pos r id
    (tendsto_id.mono_left a.c.free) (.of_forall (congrFun a.c.tick))
  have rate := mode_hasRate tune (.of_forall (congrFun (a.c.tick.trans (a.c.step.symm.trans d₀.step))))
  have hw := rate.warm (Calendar.dyadic orders r id)
  have hM := modes_ok a.c _ (mode_ok a.c tune) hw rate extra
  intro H g
  let : NeZero (group₀).P := inferInstanceAs (NeZero (a.priceBoard cal r).board.P)
  rw [Filter.eventually_all]
  intro j
  let P := (panels) g j
  exact seed_bank_bounds (a := a) (v := (v.pairAt i j).seed ha inner)
    (f := P.f) (j := P.j) ((v.pairAt i j).sampling ha inner) cal hb (φ j) (D j)
    P.charts hs d₀ hl ht hM.2.2 (η' := (v.pairAt i j).η') rfl (hE j) (hE' j)



end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray
