import SectionConjecture.LogBound.ChosenModes.Comparisons
import SectionConjecture.LogBound.ChosenModes.Outer

/-!
# Adding the calibration rates to the chosen fields

Section 23.8. The rate calculation can be done after choosing
the layer and field locations and before choosing an amplitude.
-/

namespace SectionConjecture.LogBound.ChosenModes

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides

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
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
  {N l₀ : ℕ} {P : RegionData (Register.schedule u r.round) N l₀}
  {A : P.fields.E.calibration.Amplitudes} {H : Lifts (2 * f.π.a) d} {σ : ℝ}
  {π : ℕ → Demand}

/-- One family of comparisons with countably many prescribed
tolerances suffices for each layer. The extra conditions do
not change any choice outside its scalar tests. -/
theorem works {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ : ℕ}
    (h : RegionData.Works (fun P : RegionData (Register.schedule u r.round) N l₀ =>
      ∃ π, Ready u F ε R₀ t₀ δ P π)) :
    RegionData.Works (fun P : RegionData (Register.schedule u r.round) N l₀ =>
      ∀ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in P.fields.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
        P.fields.L.toFilter atTop →
      After u F ε R₀ t₀ δ P A) := by
  intro v
  obtain ⟨q, hq⟩ := h v
  refine ⟨q, fun g b => ?_⟩
  obtain ⟨a, ha, c, x, y, hb⟩ := hq g b
  refine ⟨a, ha, c, x, y, fun hr hx hy => ?_⟩
  obtain ⟨L, π, hL⟩ := hb hr hx hy
  exact ⟨CalibratedSides.append (rates π) L, realize hL⟩

end
end SectionConjecture.LogBound.ChosenModes
