import SectionConjecture.LogBound.Simultaneous.Uniform
import SectionConjecture.LogBound.JointInputs.Runs

/-!
# A common threshold for all chart labels on a replica

Section 23.8, (21.1) and erratum A-1. The assertion given to
the two-index argument concerns a whole successful replica.
The number of labels may change at every index.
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

/-- Success at the original replica. One observation, including
the actual arithmetic addresses, works for every label of its
own finite book. -/
def Good (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)
    (H : Lifts (2 * f.π.a) d) (σ : ℝ) (i m : ℕ) : Prop :=
  ∃ v : Replica place (retained u i).reports (thin u i) (result u i) m H i σ z
      (((Register.schedule u r.round).scale i ^ 2 : ℕ) : ℝ),
    ∀ j, v.book.Fits j

/-- If all labels of every observation work, no convergence
test on the centres is needed. Use a one-point parameter space
for the already uniform assertion. -/
theorem test {T : P.Trials} (v : Run u T A H σ)
    (h : ∀ i m (e : Eligible T A i m) j, (v.sample i m e).book.Fits j) :
    v.Test := by
  refine ⟨fun _ _ => True, fun _ => .of_forall fun _ => trivial,
    Unit, inferInstance, Set.univ, isCompact_univ, fun _ _ => (),
    fun _ _ => Set.mem_univ _, ?_⟩
  intro s _ _ y _ _ _
  exact .of_forall fun i => h (s i) _ (y i).1.property (y i).2

/-- Add the threshold for the whole book to the original
field tests. Choice takes place before any private rotation.
Neither threshold needs a uniform bound in the other index. -/
theorem compile (T : P.Trials)
    (h : ∀ᶠ i in P.fields.L.toFilter, ∀ᶠ m in atTop,
      Eligible T A i m → Good u H σ i m) :
    ∃ T' : P.Trials, ∃ v : Run u T' A H σ, v.Test := by
  obtain ⟨T', ht⟩ := impose T h
  have hs (i m : ℕ) (he : Eligible T' A i m) : Good u H σ i m :=
    (ht i m he).2
  let v : Run u T' A H σ := ⟨fun i m he => (hs i m he).choose⟩
  exact ⟨T', v, test v fun i m he => (hs i m he).choose_spec⟩

/-- One scale on every retained subsequence is enough, provided
every sufficiently large replica of that scale can be used.
This order allows different requested labels on different
replicas with one choice of the original energy tests. -/
theorem along (T : P.Trials) {keep : ℕ → ℕ → Prop}
    (hu : ∀ᶠ i in P.fields.L.toFilter,
      Calibration.Usable (r := Register.schedule u r.round) P.fields.ok i (A.m i))
    (hk : ∀ n, ∀ᶠ i in P.fields.L.toFilter, keep n i)
    (h : ∀ s, Sequence A P.fields.ok keep s → Paid T A s →
      ∃ j, ∀ᶠ m in atTop, Eligible T A (s j) m → Good u H σ (s j) m) :
    ∃ T' : P.Trials, ∃ v : Run u T' A H σ, v.Test :=
  compile T (uniform T hu hk h)

end
end SectionConjecture.LogBound.Simultaneous
