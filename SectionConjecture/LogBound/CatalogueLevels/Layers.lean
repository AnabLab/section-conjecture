import SectionConjecture.LogBound.ChosenModes.Assembly
import SectionConjecture.LogBound.ThermalSamples.Grid

/-!
# Field comparisons on the actual thermal grid

Theorem 19.1 and §23.8. Use the temperatures and prices on the same selected outcomes.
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

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance : Arena.Facts := Arena.Facts.holds

/-- One thermal input built on the marked points, before the
choice of layer. The scalar demands are specified before the
amplitude. The locations are taken on the one original grid. -/
def OnGrid (F : Realization.Bands) (ε : ℝ) (R₀ t₀ N l₀ : ℕ) (δ : ℝ)
    (V : ThermalSamples.Series u) : Prop :=
  ∀ v : Grid.Rates, ∃ L : Ultrafilter ℕ, ∃ hl : L.toFilter ≤ atTop,
    ∀ g : GridInputs.Layer (input u V hl) N v, ∀ b : g.frame.Budget l₀,
      ∃ (a : ℝ) (h : 0 ≤ a) (c x y : ℝ),
        ∀ M : b.Radii c, x ≤ M.C → y ≤ M.D →
          ∃ T : b.ListAt a c, ∃ π : ℕ → Demand,
            ChosenModes.Ready u F ε R₀ t₀ δ
              (⟨input u V hl, v, g, b, a, h, c, M, T⟩ :
                RegionData (Register.schedule u r.round) N l₀) π

variable {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ N l₀ : ℕ}

/-- Both scalar demand lists and both thermal tests can be used
with the original selection. No new arithmetic level is chosen. -/
theorem before {q : Pair p R} (tested : Tested a q) (hn : 1 ≤ N)
    (h : ∀ sel, (design ha hc z).plan.Selected sel →
      ∀ u : ((design ha hc z).plan.experiments sel).s.Schedule,
        ∀ V : ThermalSamples.Series u, OnGrid u F ε R₀ t₀ N l₀ δ V) :
    Before ha hc z F ε R₀ t₀ δ := by
  refine ⟨N, l₀, hn, ?_⟩
  intro sel hs u
  obtain ⟨V⟩ := ThermalSamples.series u tested hs
  apply ChosenModes.works
  intro v
  obtain ⟨L, hl, hL⟩ := h sel hs u V v
  exact ⟨input u V hl, hL⟩

end
end SectionConjecture.LogBound.CatalogueLevels
