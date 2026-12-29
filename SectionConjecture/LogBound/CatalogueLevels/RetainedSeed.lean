import SectionConjecture.LogBound.BoundaryCosts.MovingPlant
import SectionConjecture.LogBound.CatalogueLevels.JointReading
import SectionConjecture.LogBound.SeedEstimates.SeedBudgets

/-!
# Moving seeds on the retained layer

Trchoice 396–402 and trcal 114–189. The schedule determines the
height, cloud and underlying prices. Use the retained active exponent
on each marking of every lift, before choosing the replicas.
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

variable (u) in
/-- The height of the issued seeds, in the arithmetic numbering. -/
abbrev seedHeight (i : ℕ) : ℝ := (((Register.schedule u r.round).scale i) ^ 2 : ℕ)

local notation "K" => seedHeight u

/-- Install the grid after selecting the thermal series, keeping the
entire series. In particular a supported companion selected at the
same time is still available on every original cloud. -/
theorem of_series (V : ThermalSamples.Series u) (hn : 1 ≤ N)
    (l₀ : ℕ) (l : Ultrafilter ℕ) (hl : l.toFilter ≤ atTop) :
    ∃ y : PhysicalLayer u N l₀, y.L = l ∧ y.V = V := by
  have supply := GridInputs.supply GridInputs.paths GridInputs.extend GridInputs.resolve
  obtain ⟨v, hv⟩ := GridInputs.layers supply hn
  obtain ⟨g⟩ := hv (ThermalSamples.input u V hl)
  obtain ⟨b⟩ := g.frame.supply l₀
  exact ⟨⟨l, hl, V, v, g, b⟩, rfl, rfl⟩

/-- A single threshold controls the disk and calendar on the original
thermal schedule. Keep the same varying exponent for all the tests. -/
theorem moving_calendar (hz : 1 - r.window.δ / 2 ≤ z.βmax) :
    ∀ᶠ i in Y.L.toFilter, (q.σ i : ℝ) ≤ z.βmax ∧
      Nonempty (WindowCalendar z (K i) (q.σ i)) ∧
      ∀ β ≤ z.βmax, ∀ v : ℂ, ‖v‖ ≤ Real.exp (-z.C * K i) → v ∈ specDom (K i ^ β) := by
  have h : Tendsto K Y.L.toFilter atTop := (ThermalSamples.input u Y.V Y.free).Z.grows
  filter_upwards [h.eventually (WindowCalendar.eventually z), h.eventually (eventually_inner z)]
    with i hc hi
  have hσ : (q.σ i : ℝ) ≤ z.βmax := (q.admits i).2.2.trans hz
  exact ⟨hσ, hc _ hσ, hi⟩

variable {S : MarkedWires.Shape} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame S (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => allowance (δ / 100) Bc
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)

variable {Z : Type} {A : Z → Type} [∀ j, Fintype (A j)]
  {ι : ∀ j, A j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)

/-- The small ball used by both the calibration and the issued pair. -/
abbrev seedDomain (i : ℕ) : Prop :=
  ∀ β ≤ z.βmax, ∀ v : ℂ, ‖v‖ ≤ Real.exp (-z.C * K i) → v ∈ specDom (K i ^ β)

variable {L q} (h : OrdinaryData L δ Bc)

include h in
/-- The per-marking allowance is fixed before any of the counts. -/
theorem OrdinaryData.seed_accuracy : 0 < acc := by
  have hh := allowance_pos (div_pos h.small (by norm_num : (0 : ℝ) < 100))
    (JointPlan.Frame.sourceCap_nonneg.trans h.budget)
  exact Book.accuracy_pos (div_pos (div_pos hh (by norm_num)) (by norm_num))
    (Book.groups_pos _ _)

variable (ι J H η M) in
/-- One marked pair with its comparison on the ordinary product.
Only the H test takes its product from the arc. -/
abbrev MovingEntry (i : ℕ) (hs : seedDomain (u := u) i)
    (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let zz := entry i ν j g b
  Σ v : ArchSlice.Paired (Y.V i) (ι zz) (Y.V i).c.fuel.ink z (η i) J acc (q.σ i) H (M zz),
    let s := v.seed h.seed_accuracy hs
    if j = .H then Link s (L.arc i g) tol else Link s (L.common i g) tol

variable {entry h} {i : ℕ} {hs : seedDomain (u := u) i}
  (v : ∀ ν j g b, MovingEntry ι J H η M entry h i hs ν j g b)

/-- The actual array before the choice of a replica or calendar. -/
def movingArray :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    ArchSlice.MarkedArray (Y.V i) ι z (η i) J acc (fun _ _ => q.σ i) H M
      (m := fun ν j => n i ν (decide (j = .H))) (entry i) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  ⟨fun ν j g b => (v ν j g b).1⟩


end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
