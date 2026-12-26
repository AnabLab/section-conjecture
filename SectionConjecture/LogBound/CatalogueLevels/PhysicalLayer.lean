import SectionConjecture.LogBound.CatalogueLevels.RetainedLayer
import SectionConjecture.LogBound.ChosenModes.Scalar
import SectionConjecture.LogBound.GridInputs.Path
import SectionConjecture.LogBound.GridInputs.Extension
import SectionConjecture.LogBound.GridInputs.Resolution
import SectionConjecture.LogBound.ThermalSamples.Grid

/-!
# Choosing one thermal grid and one mode on an actual selected schedule

Proof-Selection §4, Proof-Schedule §§2 and 6. Use the selected thermal
samples with a common ultrafilter and the original prices. The tests on
the exponents, the scalar tests and the energy estimate must be met by
the same mode, after the grid is fixed.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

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

local instance physicalLayerLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance physicalLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance physicalLayerArena : Arena.Facts := Arena.Facts.holds

open ChosenModes

/-- One layer at the prescribed radius. The equality between the thermal
input and the one on the actual series holds by construction. -/
structure PhysicalLayer (N l₀ : ℕ) where
  L : Ultrafilter ℕ
  free : L.toFilter ≤ atTop
  V : ThermalSamples.Series u
  rates : Grid.Rates
  g : GridInputs.Layer (input u V free) N rates
  budget : g.frame.Budget l₀

variable {N l₀ : ℕ}

/-- Take the grid from the tested levels, before any exceptional sets or
limiting exponents are chosen. The filter may itself be prescribed. -/
theorem physical_layer {q : Pair p R} (tested : Tested a q)
    (hs : (design ha hc z).plan.Selected sel) (hn : 1 ≤ N) (l₀ : ℕ)
    (L : Ultrafilter ℕ := Ultrafilter.of atTop)
    (hL : L.toFilter ≤ atTop := by exact Ultrafilter.of_le _) :
    ∃ y : PhysicalLayer u N l₀, y.L = L := by
  obtain ⟨V⟩ := ThermalSamples.series u tested hs
  have supply := GridInputs.supply GridInputs.paths GridInputs.extend GridInputs.resolve
  obtain ⟨v, hv⟩ := GridInputs.layers supply hn
  obtain ⟨g⟩ := hv (input u V hL)
  obtain ⟨b⟩ := g.frame.supply l₀
  exact ⟨⟨L, hL, V, v, g, b⟩, rfl⟩

namespace PhysicalLayer

variable {u} (y : PhysicalLayer u N l₀)

/-- The exponents on this layer with the active measurements and the
availability of every fixed dyadic mode along the same scale filter. -/
theorem exponents (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ)
    {E₀ : Set ℝ} (hE : E₀.Countable) {A : ℝ → Set ℝ} (hA : ∀ s, (A s).Countable)
    {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (hr : ∀ α σ : ℚ, r.window.admits α σ → ∀ n, ∀ᶠ i in y.L.toFilter, ready i α σ n) :
    ∃ s ∈ Active.interval r.window.toBand, s ∉ E₀ ∧
      ∃ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A s ∧
      ∃ v : (Register.retained u r.round).RetainedPair r.window.toBand y.L ready a s,
        y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
          width r.window.lambda₀ (fun i => (v.σ i : ℝ)) :=
  y.g.retained (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
    width r.window.lambda₀ (Register.square u r.round) r.window.positive hE hA hr

/-- Use the chosen radii and locations on this very square. -/
def region {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : y.budget.Radii c₀)
    (T : y.budget.ListAt a₀ c₀) : RegionData (Register.schedule u r.round) N l₀ :=
  ⟨input u y.V y.free, y.rates, y.g, y.budget, a₀, ha₀, c₀, M, T⟩

/-- Add the prepared arithmetic list to the imposed scalar tests. All modes
at or below the choice work for the retained pair. The leakage and growth
conditions use the actual retained arithmetic size. -/
theorem amplitude {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (v : (Register.retained u r.round).RetainedPair r.window.toBand y.L ready a₁ s₁)
    {a₀ c₀ : ℝ} (ha₀ : 0 ≤ a₀) (M : y.budget.Radii c₀) (T : y.budget.ListAt a₀ c₀)
    (π : ℕ → Demand) :
    let P := y.region ha₀ M T
    ∃ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in y.L.toFilter, ∀ n ≤ A.m i, ready i (v.α i) (v.σ i) n) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) ∧
      (∀ᶠ i in y.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
        y.L.toFilter atTop := by
  intro P
  let ok (i n : ℕ) := (impose P π).fields.ok i n ∧ ready i (v.α i) (v.σ i) n
  have ho (n : ℕ) : ∀ᶠ i in P.fields.L.toFilter, ok i n :=
    ((impose P π).fields.fixed n).and (v.modes n)
  obtain ⟨A, hA, ht⟩ := P.fields.E.choose (ok := ok) ho
  have hm : ∀ᶠ i in y.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i) :=
    hA.mono fun _ hi => ⟨fun n hn => (hi.1 n hn).1, hi.2⟩
  refine ⟨A, hA.mono fun _ hi n hn => (hi.1 n hn).2, hm.mono fun _ => forget P π, hm, ?_⟩
  have eq : P.fields.E.k = (Register.retained u r.round).k :=
    funext fun i => (P.fields.E.square i).trans (Register.square u r.round i).symm
  rw [eq] at ht
  exact ht

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
