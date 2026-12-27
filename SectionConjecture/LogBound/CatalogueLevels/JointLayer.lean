import SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
import SectionConjecture.LogBound.ThermalSamples.PriceBoards
import SectionConjecture.LogBound.PriceChange.Joint

/-!
# Supported prices for the original physical layer

Section 23.8 and Proof-PrescribedRows §3. Choose the supported prices
before the grid. Use the original prices in the grid and in the issued
programmes, and the supported prices in the auxiliary GHZ system.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open VolumeComparison Schanuel Schanuel.ThermalPrice

local instance jointLayerLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {x x' : ℝ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {R : Roof qbar Set.univ}
  {v : ∀ i, Thermal (tick (τ i))}

/-- Change the label of the scale by an equality, keeping the entire
pod definitionally unchanged. -/
def Sample.atSize (a : Sample x U τ v) (e : x = x') : Sample x' U τ v where
  c := ⟨a.c.pod, a.c.free, a.c.step, a.c.tick, a.c.large.trans_eq e,
    a.c.J, a.c.bottom, a.c.depth, a.c.colder⟩
  filter := a.filter
  east := a.east
  value := a.value
  matched := by
    subst x'
    exact a.matched
  laws := a.laws

variable {a : Sample x U τ v} (h : Companion R a)

/-- The price function and every supported day are unchanged by the
same identification of sizes. -/
def Companion.atSize (e : x = x') : Companion R (a.atSize e) where
  step := h.step
  price := h.price
  agree := h.agree
  bounds := h.bounds
  values := h.values
  fixed := h.fixed
  value := h.value
  matched := by
    subst x'
    exact h.matched
  laws := h.laws

/-- The board, including the raw counts and their cloud limit, does
not depend on which of the two thermal prices is used. -/
theorem Companion.priceBoard_eq {z : Construction.Regime} {s : ℝ}
    (w : PriceBounds.WindowCalendar z x s) (m : ℕ) :
    h.sample.priceBoard w m = a.priceBoard w m := rfl

end
end SectionConjecture.LogBound.ThermalSamples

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

local instance companionLayerLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance companionLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance companionLayerArena : Arena.Facts := Arena.Facts.holds

open ChosenModes

variable {N l₀ : ℕ}

/-- The original grid on a prescribed outer filter together with the
compatible supported realization chosen at every retained index. -/
theorem physical_layer_joint {q : Pair p R} (tested : Tested a q)
    (hs : (design ha hc z).plan.Selected sel) (hn : 1 ≤ N) (l₀ : ℕ)
    (L : Ultrafilter ℕ := Ultrafilter.of atTop)
    (hL : L.toFilter ≤ atTop := by exact Ultrafilter.of_le _) :
    ∃ y : PhysicalLayer u N l₀, y.L = L ∧ Nonempty (∀ j, Companion R (y.V j)) := by
  obtain ⟨V, ⟨H⟩⟩ := ThermalSamples.series_joint u tested hs
  have supply := GridInputs.supply GridInputs.paths GridInputs.extend GridInputs.resolve
  obtain ⟨v, hv⟩ := GridInputs.layers supply hn
  obtain ⟨g⟩ := hv (input u V hL)
  obtain ⟨b⟩ := g.frame.supply l₀
  exact ⟨⟨L, hL, V, v, g, b⟩, rfl, ⟨H⟩⟩

namespace PhysicalLayer

variable {u} (y : PhysicalLayer u N l₀) (j : ℕ)

/-- The very same thermal sample at the arithmetic size expected
by `PricePlan.packetCounts.issued`. -/
abbrev packetSample :=
  (y.V j).atSize (congrArg (fun n : ℕ => (n : ℝ)) (RowAssembly.Lists.scale u j).symm)

/-- The packet's companion still uses the original system of days. -/
abbrev packetCompanion (h : Companion R (y.V j)) : Companion R (y.packetSample j) :=
  h.atSize (congrArg (fun n : ℕ => (n : ℝ)) (RowAssembly.Lists.scale u j).symm)

/-- Equality directly in the grid's price type at every successful
observation, including early successes before eventual agreement. -/
theorem price_ok (h : Companion R (y.V j)) {m n l : ℕ} (ho : (result u j).ok m n l) :
    ((input u y.V y.free).Z.fuel j).price (thin u j ((result u j).index n)) =
      h.price (thin u j ((result u j).index n)) := by
  have hp := Companion.value_ok (retained u j) (thin u j) (result u j) h ho
  exact eq_of_heq ((ThermalSamples.price_eq u y.V y.free j n l).trans hp.symm)

/-- On the original grid the bounds are needed only on successful
observations. The supported system gives them at each such day. -/
theorem bounds_ok (h : Companion R (y.V j)) {m n l : ℕ} (ho : (result u j).ok m n l) :
    ∃ σ, ExactCosts.PriceBounds R.bench none σ
      (((input u y.V y.free).Z.fuel j).price (thin u j ((result u j).index n))) := by
  rw [y.price_ok j h ho]
  exact h.bounds _

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
