import SectionConjecture.LogBound.CatalogueLevels.MovingReading

/-!
# One retained issue for the joint reading

Trsync 100–131 and trmean 190–268. Choose the day once, before any pair is chosen.
Both picks receive the evidence identifying the actual issued occurrences
and the fixed normalized instructions of that day.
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

/-- Both picks use the same witness of the issued occurrences. -/
theorem JointReading.moving_at_day {Day : ℕ → Type*} (valid issued : ∀ i, Day i → Prop)
    (reads : ∀ i, Day i → ∀ hs ν j g b, MovingEntry ι J H η M entry h i hs ν j g b → Prop)
    (hz : 1 - r.window.δ / 2 ≤ z.βmax)
    (days : ∀ᶠ i in Y.L.toFilter, ∃ s : Day i, valid i s ∧ issued i s)
    (ordinary : ∀ᶠ i in Y.L.toFilter, ∀ s : Day i, valid i s → issued i s →
      ∀ hs ν j, j ≠ .H → ∀ g b, ∃ t, reads i s hs ν j g b t)
    (atH : ∀ᶠ i in Y.L.toFilter, ∀ s : Day i, valid i s → issued i s →
      ∀ hs ν g b, ∃ t, reads i s hs ν .H g b t) :
    ∃ R : JointReading L δ Bc n (fun i _ _ => q.σ i), ∀ i hi,
      ∃ s : Day i, valid i s ∧ issued i s ∧ ∃ d : MovingDay ι J H η M entry h i,
        R.planted i hi = movingPlant (h := h) (hs := d.inner) (entry := entry) d.pair ∧
          ∀ ν j g b, reads i s d.inner ν j g b (d.pair ν j g b) := by
  let good : ∀ i hs ν j g b, MovingEntry ι J H η M entry h i hs ν j g b → Prop :=
    fun i hs ν j g b t =>
      ∀ hd : ∃ s : Day i, valid i s ∧ issued i s, reads i hd.choose hs ν j g b t
  have pick : ∀ᶠ i in Y.L.toFilter, ∀ hs ν j g b, ∃ t, good i hs ν j g b t := by
    filter_upwards [days, ordinary, atH] with i hd ho hh
    intro hs ν j g b
    obtain ⟨hv, hn⟩ := hd.choose_spec
    by_cases hj : j = .H
    · subst j
      obtain ⟨t, ht⟩ := hh hd.choose hv hn hs ν g b
      exact ⟨t, fun _ => ht⟩
    · obtain ⟨t, ht⟩ := ho hd.choose hv hn hs ν j hj g b
      exact ⟨t, fun _ => ht⟩
  obtain ⟨R, hR⟩ := JointReading.moving good hz pick days
  refine ⟨R, fun i hi => ?_⟩
  obtain ⟨hd, d, hp, hg⟩ := hR i hi
  exact ⟨hd.choose, hd.choose_spec.1, hd.choose_spec.2, d, hp, fun ν j g b => hg ν j g b hd⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
