import SectionConjecture.LogBound.Simultaneous.Stage

/-!
# One cast for the finite list at each large replica

Section 23.8, (21.1) and [M, K.3]. The season projects
onto the entire tail filter. Existence for a cofinal subsequence
of replica exponents would not suffice.
-/

namespace SectionConjecture.LogBound.Simultaneous

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RetainedTests RowAssembly.Lists JointInputs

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

open LimitStates
local instance : GlobalRecentering := GlobalRecentering.holds

/-- The realization space at the actual thermal input of the
schedule. In particular the exponent is part of the cast. -/
abbrev Cast (P : RegionData (Register.schedule u r.round) N l₀) (i : ℕ) :=
  (P.q.Z.fuel i).ink.Listener

/-- Intersect the individual tests *before* extracting a cast.
The finite label set and the dependent data at each label can
vary freely with the scale. The assembly can impose further
tests on that same cast. -/
theorem casts {i : ℕ} {J : Type*} [Finite J] {T : P.Trials}
    {D : J → Cast P i → Type*}
    (available : ∀ j, ∀ᶠ c in (P.q.Z.fuel i).ink.season.L, Nonempty (D j c))
    (assemble : ∀ᶠ c in (P.q.Z.fuel i).ink.season.L,
      Eligible T A i c.n → (∀ j, D j c) → Good u H σ i c.n) :
    ∀ᶠ m in atTop, Eligible T A i m → Good u H σ i m := by
  have h : ∀ᶠ c in (P.q.Z.fuel i).ink.season.L,
      Eligible T A i c.n → Good u H σ i c.n := by
    filter_upwards [eventually_all.mpr available, assemble] with c hc ha
    exact fun he => ha he (fun j => (hc j).some)
  filter_upwards [(P.q.Z.fuel i).ink.season.showtime h] with m hm
  obtain ⟨c, rfl, hc⟩ := hm
  exact hc

end
end SectionConjecture.LogBound.Simultaneous
