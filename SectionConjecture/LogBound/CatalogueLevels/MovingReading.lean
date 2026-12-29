import SectionConjecture.LogBound.CatalogueLevels.LinkedSlices
import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed

/-!
# Joint readings from the array of retained moving seeds

Trcal 114–189. Keep the links and every further test on the pairs
when choosing one array on a large set of the original heights.
The calendar for the retained exponent uses the original days.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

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

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

variable {S : MarkedWires.Shape} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame S (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

variable {Z : Type} {A : Z → Type} [∀ j, Fintype (A j)]
  {ι : ∀ j, A j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)

variable {L q entry} {h : OrdinaryData L δ Bc} {i : ℕ} {hs : seedDomain (u := u) i}

/-- The linked plant on one retained day, using every lift and all
of its markings in their original order. -/
def movingPlant (v : ∀ ν j g b, MovingEntry ι J H η M entry h i hs ν j g b) :
    Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (fun _ _ => q.σ i) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  Plant.Linked.ofMoving (a := Y.V i) (ε := allowance (δ / 100) Bc)
    (L.common i) (L.arc i) (movingArray (entry := entry) (hs := hs) (h := h) v)
    h.seed_accuracy hs (fun ν j g b => (v ν j g b).2)

variable (ι J H η M entry h) in
/-- All selected entries at one height. Existence of a calendar here
leaves the choice of the actual calendar and replica free. -/
structure MovingDay (i : ℕ) where
  calendar : Nonempty (WindowCalendar z (seedHeight u i) (q.σ i))
  inner : seedDomain (u := u) i
  pair : ∀ ν j g b, MovingEntry ι J H η M entry h i inner ν j g b

variable (good : ∀ i hs ν j g b, MovingEntry ι J H η M entry h i hs ν j g b → Prop)

/-- Retain the marking identities on one common large set. Neither
the lifts nor the multiplicities are required to be fixed in height. -/
theorem moving_days (hz : 1 - r.window.δ / 2 ≤ z.βmax)
    (pick : ∀ᶠ i in Y.L.toFilter, ∀ hs ν j g b, ∃ x, good i hs ν j g b x) :
    ∀ᶠ i in Y.L.toFilter, ∃ d : MovingDay ι J H η M entry h i,
      ∀ ν j g b, good i d.inner ν j g b (d.pair ν j g b) := by
  filter_upwards [moving_calendar (Y := Y) q hz, pick] with i hi hp
  choose v hv using hp hi.2.2
  exact ⟨⟨hi.2.1, hi.2.2, v⟩, hv⟩

/-- Install the arrays on the same large set as the further day tests,
keeping an equality of the full dependent pair of plant and links. -/
theorem JointReading.moving (hz : 1 - r.window.δ / 2 ≤ z.βmax)
    (pick : ∀ᶠ i in Y.L.toFilter, ∀ hs ν j g b, ∃ x, good i hs ν j g b x)
    {days : ℕ → Prop} (hd : ∀ᶠ i in Y.L.toFilter, days i) :
    ∃ w : JointReading L δ Bc n (fun i _ _ => q.σ i), ∀ i hi,
      days i ∧ ∃ d : MovingDay ι J H η M entry h i,
        w.planted i hi = movingPlant (h := h) (hs := d.inner) (entry := entry) d.pair ∧
          ∀ ν j g b, good i d.inner ν j g b (d.pair ν j g b) := by
  let e : ℕ → Request (2 * f.π.a) d → Test → ℝ := fun i _ _ => q.σ i
  let extra (i : ℕ) (P : Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i)) :=
    days i ∧ ∃ d : MovingDay ι J H η M entry h i,
      P = movingPlant (h := h) (hs := d.inner) (entry := entry) d.pair ∧
        ∀ ν j g b, good i d.inner ν j g b (d.pair ν j g b)
  refine JointReading.assemble (n := n) (e := e) (L := L)
    h.small h.budget h.displays h.products h.ordinary h.speed extra ?_
  filter_upwards [hd, moving_days good hz pick] with i hi ⟨d, hv⟩
  exact ⟨_, hi, d, rfl, hv⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
