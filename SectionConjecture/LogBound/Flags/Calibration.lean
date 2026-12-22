import SectionConjecture.LogBound.Flags.Receiver
import SectionConjecture.LogBound.Flags.Schedule
import SectionConjecture.LogBound.Flags.System

/-!
# From an arithmetic schedule and geometric tests to a system

§23.8 (`sec:choose5`) and the proof of Theorem 19.1. The selection of
the arithmetic data precedes the choice of the grid, the amplitude and
the finite geometric tests. The grid may pass to a finer filter. The
hot rank estimates are indexed by the actual integer scales k.
-/

open Filter Topology
open scoped Classical

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- At a successful replica the first bit at the origin of the orbit
already forces the eventual template conditions (end of the application
of Lemma 23.2). -/
theorem Experiment.Outcome.origin {e : Experiment} (r : e.Outcome) {j : ℕ}
    (h : r.success j) : ∀ᶠ l in atTop, r.ok j l 0 := by
  filter_upwards [h] with l hl
  by_contra hf
  have ht := hl 1
  norm_num [hf] at ht

variable {s : Survey} {r : s.Schedule} {h d R t : ℕ} {η₀ C δ : ℝ}

/-- Geometric choices in §23.8 up to the energy estimates. The filter
selects grid data, and the cap includes the retained amplitudes and
any further restrictions on the scalar preparation. -/
structure Calibration (r : s.Schedule) where
  l : Filter ℕ
  [nonempty : l.NeBot]
  large : l ≤ atTop
  Γ : ℕ → Type
  E : ∀ i, Γ i → ℝ
  small : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ g, E i g ≤ ε
  cap : ℕ → ℕ
  retained : ∀ i, cap i ≤ r.depth i
  grows : Tendsto cap l atTop

attribute [instance] Calibration.nonempty

namespace Calibration

variable (g : Calibration r)

/-- A single retained dyadic amplitude with small transport leakage
for every marking, as in Proposition A.1 and addendum Proposition 16. -/
structure Amplitudes where
  m : ℕ → ℕ
  le : ∀ i, m i ≤ r.depth i
  scalar : ∀ i, m i ≤ g.cap i
  grows : Tendsto m g.l atTop
  small : Tendsto (fun i => Amplitude.dyadic (m i)) g.l (𝓝 0)
  leaks : ∀ᶠ i in g.l, ∀ y, g.E i y / Amplitude.dyadic (m i) + Amplitude.dyadic (m i) ≤
    2 * Amplitude.dyadic (m i)

/-- Amplitudes are chosen after the common grid and before the
replica thresholds. -/
theorem amplitudes : Nonempty g.Amplitudes := by
  obtain ⟨m, hc, ht, hd, hl⟩ := Amplitude.common g.grows g.small
  exact ⟨⟨m, fun i => (hc i).trans (g.retained i), hc, ht, hd, hl⟩⟩

/-- The complex estimates and finite test lists after the amplitude
is fixed. At each scale, each auxiliary condition has its own replica
threshold. Arithmetic success is only imposed on using the tests. -/
structure Calculations (a : g.Amplitudes) (h d R t : ℕ) (η₀ C δ : ℝ) where
  data : ComplexData h d R t η₀ C (g.l.map r.scale)
  targets : ℕ → Targets h d
  limits : Limits g.l targets data.g
  error : ℕ → ℝ
  vanishes : Tendsto error g.l (𝓝 0)
  checks : ℕ → Type
  [finite : ∀ i, Finite (checks i)]
  ready : ∀ i, checks i → ℕ → Prop
  late : ∀ᶠ i in g.l, ∀ c, ∀ᶠ j in atTop, ready i c j
  tests : ∀ᶠ i in g.l, a.m i ≤ r.depth i →
    (∀ y, g.E i y / Amplitude.dyadic (a.m i) + Amplitude.dyadic (a.m i) ≤
      2 * Amplitude.dyadic (a.m i)) →
    ∀ j, (r.result i).success j → (∀ c, ready i c j) →
    Nonempty (ReplicaTests (targets i) (δ / 100 + error i)
      (r.result i).cloud ((r.result i).ok j))

attribute [instance] Calculations.finite

namespace Calculations

variable {g} {a : g.Amplitudes} (z : g.Calculations a h d R t η₀ C δ)

/-- Fix the cloud before the successful replica. Intersect all
replica thresholds at this scale, with no bound on the number of
geometric tests across scales. -/
theorem selections : ∀ᶠ i in g.l,
    Nonempty (Selection (z.targets i) (δ / 100 + z.error i)) := by
  have ho := Amplitude.replicas z.late
    (success := fun i j => (r.result i).success j) (.of_forall fun i => (r.result i).often)
  filter_upwards [ho, z.tests, a.leaks] with i hi he hl
  let p := r.result i
  refine ⟨⟨p.cloud, p.ok, fun j => p.success j ∧ ∀ c, z.ready i c j,
    hi.mono (fun j hj => ⟨hj, p.prefixes j hj.1⟩), .of_forall ?_⟩⟩
  intro j hj
  exact (he (a.le i) hl j hj.1 hj.2).map ReplicaTests.replica

/-- Return to the actual integer scales. No information about
the inactive indices is needed, even for the rank estimates. -/
def system : System h d R t η₀ C δ where
  l := g.l.map r.scale
  large := r.strictMono.tendsto_atTop.mono_left g.large
  data := z.data
  targets := Function.extend r.scale z.targets z.targets
  limits := by
    constructor
    · intro ν j
      rw [tendsto_map'_iff]
      simpa only [Function.comp_def, r.strictMono.injective.extend_apply]
        using z.limits.anchor ν j
    · intro ν j
      rw [tendsto_map'_iff]
      simpa only [Function.comp_def, r.strictMono.injective.extend_apply]
        using z.limits.geometric ν j
  error := Function.extend r.scale z.error z.error
  vanishes := by
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, r.strictMono.injective.extend_apply] using z.vanishes
  selection := by
    rw [eventually_map]
    simpa only [r.strictMono.injective.extend_apply] using z.selections

end Calculations
end Calibration

/-- The arithmetic and geometric input before any selections.
The realization clause is conditional on a successful schedule.
In particular it need not supply geometric tests for every sample. -/
structure Preparation (h d R t : ℕ) (η₀ C δ : ℝ) where
  survey : Survey
  moments : survey.Estimates
  grids : ∀ r : survey.Schedule, ∃ g : Calibration r, ∀ a : g.Amplitudes,
    Nonempty (g.Calculations a h d R t η₀ C δ)

/-- §23.8, construction of a system from first moments and the
geometric calculations at the same successful samples. -/
theorem Preparation.system (w : Preparation h d R t η₀ C δ) :
    Nonempty (System h d R t η₀ C δ) := by
  obtain ⟨r⟩ := w.survey.schedule w.moments
  obtain ⟨g, hg⟩ := w.grids r
  obtain ⟨m⟩ := g.amplitudes
  obtain ⟨z⟩ := hg m
  exact ⟨z.system⟩

end
end SectionConjecture.LogBound.Flags
