import SectionConjecture.LogBound.JointInputs.Runs

/-!
# From one prescribed family to a scheduled design

Section 23.8, Lemma 17.1 (`lem:table`) and Theorem 19.1
(`thm:pair5`). All tests run on the same joint experiment,
after a common choice of field bounds for both lists.
-/

namespace SectionConjecture.LogBound.JointInputs

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RetainedTests RowAssembly.Lists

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

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
  {N l₀ : ℕ} {P : RegionData (Register.schedule u r.round) N l₀}
  {A : P.fields.E.calibration.Amplitudes} {H : Lifts (2 * f.π.a) d} {σ : ℝ}

variable {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ : ℕ}

/-- The tests at one amplitude. The parameter t₀ is the
reference time. It need not equal the arithmetic level
increment t. Only the short registers require comparisons. -/
def After (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ)
    (P : RegionData (Register.schedule u r.round) N l₀)
    (A : P.fields.E.calibration.Amplitudes) : Prop :=
  ∃ K : Wires F ε (2 * f.π.a) d (Register.schedule u r.round).scale,
    K.Fits (Register.retained u r.round).k P.fields.L.toFilter ∧
    ∃ H : Lifts (2 * f.π.a) d, H.Regular P.fields.L.toFilter ∧
      Tables K H r.window.toBand (Register.retained u r.round).k
        (Register.retained u r.round).depth R₀ t₀ P.fields.L.toFilter ∧
      (K.Short (Register.retained u r.round).k P.fields.L.toFilter →
        ∀ η : ℝ, 0 < η → ∃ T : P.Trials, ∃ v : Run u T A H (δ / 100 + η), v.Test)

/-- Build the simultaneous observations from the separate
factor estimates only after the available tests have been fixed. -/
theorem After.realize (h : After u F ε R₀ t₀ δ P A)
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) :
    Nonempty (AtAmplitude (RowAssembly.Lists.design ha hc z) sel u F ε d R₀ t₀ δ A) := by
  obtain ⟨K, hk, H, hh, ht, test⟩ := h
  refine ⟨K, hk, H, hh, ht, ?_⟩
  intro hs η hη
  obtain ⟨T, v, hv⟩ := test hs η hη
  exact v.chosen hv hu

/-- The width and rank bound come before the grid, and the
amplitude after the energy and hole estimates. The test data can
depend on the actual experiment at the selected levels. -/
def Before (ha : r.Affine) (hc : a.Costs place) (z : Construction.Regime)
    (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ) : Prop :=
  ∃ N l₀ : ℕ, 1 ≤ N ∧
    ∀ sel, (RowAssembly.Lists.design ha hc z).plan.Selected sel →
    ∀ u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule,
    RegionData.Works (fun P : RegionData (Register.schedule u r.round) N l₀ =>
      ∀ A : P.fields.E.calibration.Amplitudes,
      (∀ᶠ i in P.fields.L.toFilter,
        Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained u r.round).k i))
        P.fields.L.toFilter atTop →
      After u F ε R₀ t₀ δ P A)

/-- Assemble the scheduled design without postulating the
existence of fields, a prepared pair or an arbitrary subsequence
selection. The only thermal input is the grid supply. -/
theorem Before.schedule (h : Before ha hc z F ε R₀ t₀ δ) (supply : GridInputs.Supply) :
    (RowAssembly.Lists.design ha hc z).Scheduled F ε d R₀ t₀ δ := by
  obtain ⟨N, l₀, hn, make⟩ := h
  intro sel hs u
  obtain ⟨P, hp⟩ := RegionData.assemble supply hn (make sel hs u)
  exact ⟨P.fields, fun A hu ht => (hp A hu ht).realize hu⟩

end
end SectionConjecture.LogBound.JointInputs
