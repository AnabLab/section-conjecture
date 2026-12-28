import SectionConjecture.LogBound.CatalogueLevels.SlotLinks

/-!
# Link the paid ordinary reading at the actual address

Trmark 155–220 and trchoice 348–425. The band estimate on the
nominated moving point and the comparison with the split apply
at this same marked occurrence. Its entire bundle is retained.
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

local instance slotSky : InterpolationSystem := recovery.sky
local instance slotRecentering : GlobalRecentering := GlobalRecentering.holds
local instance slotLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance slotFacts : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame W.shape (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => PassiveWindows.allowance (δ / 100) Bc
open ProbeProducts Grid

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)
variable {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)
variable {entry} {ν : Request (2 * f.π.a) d} {j : Test} {g : frame.Γ i}
  {b₀ : Fin (n i ν (decide (j = .H)))}

local notation "addr₀" => entry i ν j g b₀
local notation "slot₀" => SlotData q width δ Bc P C A ι J H η M entry i ν j g b₀

/-- Link the declared address using the two charts supplied by the
paired observation. The paid pair itself is unchanged. -/
theorem SlotData.link_exact (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
    (he : NearSplit q L P C A δ Bc i) (hj : j ≠ .H) :
    letI := (Y.V i).c.fuel.regular
    letI := (Y.V i).laws
    ∀ (v : ArchSlice.Paired (Y.V i) (ι addr₀) (Y.V i).c.fuel.ink z
        (η i) J acc (q.σ i) H (M addr₀)),
      BandCharts Y q W width P i frame.common (C i g) v tol →
      ∃ t : MovingEntry ι J H η M entry h i hs ν j g b₀, t.1 = v := by
  let := (Y.V i).c.fuel.regular
  let := (Y.V i).laws
  intro v maps
  let s : slot₀ := ⟨v, by rw [ite_eq_right hj]; exact maps⟩
  exact ⟨s.link h hs he, rfl⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
