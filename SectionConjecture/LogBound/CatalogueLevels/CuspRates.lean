import SectionConjecture.LogBound.CatalogueLevels.VisitSlots
import SectionConjecture.LogBound.SeedEstimates.GridPairing

/-!
# The speed for the local comparison on the generating line

Fxgrid 31–47, trcal 87–102, 114–189, 238–258 and the grid estimate of [A, G.9–11].
The upper depth pays for horizontal travel. The smaller cusp
exponent pays for the comparison of two nearby marked flags.
Choose the rates before either exponent, independently of the
schedule. Only the orbit part of the estimate needs replacing.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel Filter Topology
open Transport Transport.PeriodCalibration MumfordTate.Spec
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

namespace SeedEstimates.HodgeState

variable {α : Type} {k : α → ℝ} {a : ∀ i, ThermalData (k i)}
    {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (sequence a grows).B t}

/-- Hold the edge estimate fixed, including its original amplitude
and number of holes. Only the rank bound enters the new event. -/
theorem cusp_pairing {s : ℕ → ℝ} {b : Bond}
    (grid : PeriodBounds.Grid.All (sequence a grows).K N s b W) (d : ℕ) :
    ∀ᶠ i in U, ∀ L : TensorBand, Fintype.card L.n ≤ d →
      ∀ B : Pairing L.n, B.L < N →
      ∀ (D e u : ℝ) (h : ℕ), s (Fintype.card L.n) + 1 ≤ u →
        PairingBounds L B (a := a i) (Vec.line W i 0) D e h →
        PairingBounds L B (a := a i) (Vec.line W i 0) u e h := by
  have up := Real.tendsto_exp_atTop.comp (grows.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  filter_upwards [grows.eventually_gt_atTop 0,
    (eventually_all_finite (Set.finite_Iic d)).mpr fun n _ => up.eventually_ge_atTop (force n)]
    with i hk cost L hL B hB D e u h speed paid
  obtain ⟨_, r, _, hr, edges, _, _, price⟩ := paid.rates
  refine ⟨paid.localized, paid.maxwell, Real.exp (s (Fintype.card L.n) * k i), r,
    (Real.exp_pos _).le, hr, edges, ?_, ?_, price⟩
  · intro p hp
    rw [← Nat.card_eq_fintype_card]
    apply grid.rate (fun x => (p x, 0 - p x)) i
    intro x
    have := hp x
    simp only [PeriodBounds.Grid.In]
    omega
  · refine (mul_le_mul_of_nonneg_right (cost _ hL) (Real.exp_pos _).le).trans ?_
    change Real.exp (k i / 2) * Real.exp (s (Fintype.card L.n) * k i) ≤ halfStep _ _
    rw [← Real.exp_add, halfStep, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right speed hk.le]

end SeedEstimates.HodgeState

open Flags RetainedTests

namespace GridInputs

/-- This choice precedes the regime, the wire limits and even the
schedule. There is no requirement of monotonicity in the rank. -/
structure CuspRates (N d : ℕ) where
  rates : PeriodBounds.Grid.Rates
  u : ℝ
  pos : 0 < u
  speed (n : ℕ) : n ≤ d → rates.speed n + 1 ≤ u
  layer : ∀ {w : Survey} {r : w.Schedule} (q : Input r), Nonempty (Layer q N rates)

theorem cusp_rates {N : ℕ} (hn : 1 ≤ N) (d : ℕ) : Nonempty (CuspRates N d) := by
  obtain ⟨v, hv⟩ := layers (supply paths extend resolve) hn
  obtain ⟨u, hu⟩ := ((Set.finite_Iic d).image (fun n => v.speed n + 1)).bddAbove
  exact ⟨⟨v, max 1 u, zero_lt_one.trans_le (le_max_left _ _),
    fun n hn => (hu (Set.mem_image_of_mem _ hn)).trans (le_max_right _ _), hv⟩⟩

end GridInputs

namespace CatalogueLevels

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open ChosenModes
variable {N l₀ rank : ℕ}

/-- Take the physical layer on the actual levels with the preassigned rates. -/
theorem layer_of_cusp_rates (v : GridInputs.CuspRates N rank)
    {q : Pair p R} (tested : Tested a q)
    (hs : (design ha hc z).plan.Selected sel) (l₀ : ℕ)
    (L : Ultrafilter ℕ) (hL : L.toFilter ≤ atTop) :
    ∃ y : PhysicalLayer u N l₀, y.L = L ∧ y.rates = v.rates := by
  obtain ⟨V⟩ := ThermalSamples.series u tested hs
  obtain ⟨g⟩ := v.layer (input u V hL)
  obtain ⟨b⟩ := g.frame.supply l₀
  exact ⟨⟨L, hL, V, v.rates, g, b⟩, rfl, rfl⟩

/-- Intersect this event with AtOrders once. Even the lower exponent can
vary on the later wire, subject to the common lower bound. -/
theorem PhysicalLayer.cusp_rates (Y : PhysicalLayer u N l₀)
    (v : GridInputs.CuspRates N rank) (hv : Y.rates = v.rates) :
    ∀ᶠ i in Y.L.toFilter, ∀ L : TensorBand, Fintype.card L.n ≤ rank →
      ∀ B : Pairing L.n, B.L < N →
      ∀ (D e c : ℝ) (h : ℕ), v.u ≤ c →
        PairingBounds L B (a := Y.thermalSeed i) (Vec.line Y.g.W i 0) D e h →
        PairingBounds L B (a := Y.thermalSeed i) (Vec.line Y.g.W i 0) c e h := by
  filter_upwards [SeedEstimates.HodgeState.cusp_pairing (a := Y.thermalSeed) (U := Y.L)
    (grows := (ThermalSamples.input u Y.V Y.free).Z.grows) (t := GridInputs.cap)
    (W := Y.g.W) Y.g.all rank] with i test L hL B hB D e c h hc
  apply test L hL B hB D e c h
  rw [hv]
  exact (v.speed _ hL).trans hc

end CatalogueLevels
end SectionConjecture.LogBound
