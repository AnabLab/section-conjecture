import SectionConjecture.LogBound.ChosenModes.Trials
import SectionConjecture.LogBound.JointInputs.Schedule

/-!
# Comparisons at the chosen amplitude

Sections 17 and 23.8. The table and the verification of
the short-register estimates are required for the very same
wire choices and list of lift measurements.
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

/-- Group all the data that must refer to the very same
registers, lifts and observed coordinates. The labels for
the short comparisons may vary with the requested accuracy. -/
structure Comparisons (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ)
    (P : RegionData (Register.schedule u r.round) N l₀)
    (π : ℕ → Demand) (A : P.fields.E.calibration.Amplitudes) where
  K : Wires F ε (2 * f.π.a) d (Register.schedule u r.round).scale
  fits : K.Fits (Register.retained u r.round).k P.fields.L.toFilter
  H : Lifts (2 * f.π.a) d
  regular : H.Regular P.fields.L.toFilter
  table : Tables K H r.window.toBand (Register.retained u r.round).k
    (Register.retained u r.round).depth R₀ t₀ P.fields.L.toFilter
  test : K.Short (Register.retained u r.round).k P.fields.L.toFilter →
    ∀ η : ℝ, 0 < η → ∃ T : P.Trials, Pass T π A H (δ / 100 + η)

variable {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ : ℕ}

/-- The new scalar tests affect neither the energy fields
nor the short registers. All comparisons for a given choice
of amplitude use the original trial family. -/
theorem after (v : Comparisons u F ε R₀ t₀ δ P π A)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) :
    After u F ε R₀ t₀ δ (impose P π) A := by
  refine ⟨v.K, v.fits, v.H, v.regular, v.table, ?_⟩
  intro hs η hη
  obtain ⟨T, ht⟩ := v.test hs η hη
  exact compile ht hu

/-- The geometric data after specifying the field lists.
The demands are prescribed before the amplitude. The original
scalar and area estimates can be used in the construction. -/
def Ready (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ)
    (P : RegionData (Register.schedule u r.round) N l₀) (π : ℕ → Demand) : Prop :=
  ∀ A : P.fields.E.calibration.Amplitudes,
    (∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) →
    (∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i)) →
    Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
      P.fields.L.toFilter atTop →
    Nonempty (Comparisons u F ε R₀ t₀ δ P π A)

/-- The original demands and location family suffice for all
amplitudes supplied by the strengthened scalar tests. -/
theorem realize (h : Ready u F ε R₀ t₀ δ P π) (A : (impose P π).fields.E.calibration.Amplitudes)
    (hu : ∀ᶠ i in (impose P π).fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) (impose P π).fields.ok i (A.m i))
    (ht : Tendsto (fun i =>
      Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
      (impose P π).fields.L.toFilter atTop) :
    After u F ε R₀ t₀ δ (impose P π) A := by
  obtain ⟨v⟩ := h A (hu.mono fun _ => forget P π) hu ht
  exact after v hu

end
end SectionConjecture.LogBound.ChosenModes
