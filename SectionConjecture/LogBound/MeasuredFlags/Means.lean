import SectionConjecture.LogBound.MeasuredFlags.Weights

/-!
# Compressing a varying family of simultaneous measurements

Sections 15–16, Theorem 19.1 (`thm:pair5`) and §23.8.
For each ordinary index, preserve a finite list of observables on
the same good representatives. A vanishing loss from deleting the
bad set suffices. Both the population and its distribution can vary.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Active Active.Stage
open scoped Classical

/-- A probability distribution on the finite population at each index. -/
structure Population (Γ : ℕ → Type*) [∀ i, Fintype (Γ i)] where
  weight : ∀ i, Γ i → ℝ
  nonneg : ∀ i a, 0 ≤ weight i a
  total : ∀ i, ∑ a, weight i a = 1

namespace Population

variable {Γ : ℕ → Type*} [∀ i, Fintype (Γ i)] {D : Type*} [Fintype D]
variable (w : Population Γ) (x : ∀ i, Γ i → D → ℝ) (G : ∀ i, Set (Γ i))

/-- Full mean before excluding any entries. -/
def mean (i : ℕ) (j : D) : ℝ :=
  ∑ a, w.weight i a * x i a j

/-- Probability of failing at least one required test. -/
def loss (i : ℕ) : ℝ :=
  ∑ a, if a ∈ G i then 0 else w.weight i a

/-- One list at each index, of length bounded independently of the
population, with all slots good eventually. Only the product of
the discarded mass and the coordinate range must go to zero. -/
theorem select {L : Filter ℕ} {B : ℕ → ℝ}
    (hd : ∀ᶠ i in L, ∀ a b j, |x i a j - x i b j| ≤ B i)
    (hm : ∀ᶠ i in L, w.loss G i < 1)
    (ht : Tendsto (fun i => w.loss G i * B i) L (𝓝 0)) :
    ∃ p : ∀ i, WeightedSample (Γ i) (Fintype.card D + 1),
      (∀ᶠ i in L, ∀ a, (p i).index a ∈ G i) ∧
      ∀ j, Tendsto (fun i => w.mean x i j - (p i).mean (fun a => x i a j)) L (𝓝 0) := by
  let ok (i : ℕ) := (∀ a b j, |x i a j - x i b j| ≤ B i) ∧ w.loss G i < 1
  have h (i : ℕ) : ∃ p : WeightedSample (Γ i) (Fintype.card D + 1),
      ok i → (∀ a, p.index a ∈ G i) ∧
        ∀ j, |w.mean x i j - p.mean (fun a => x i a j)| ≤ w.loss G i * B i := by
    by_cases hi : ok i
    · obtain ⟨r, hr⟩ := WeightedSample.good (x i) (w.nonneg i) (w.total i) (G i) hi.1 hi.2
      refine ⟨⟨fun j => r.index j, r.weight, r.nonneg, r.total⟩, fun _ =>
        ⟨fun a => (r.index a).property, fun j => ?_⟩⟩
      rw [abs_sub_comm]
      exact hr j
    · obtain ⟨r, _⟩ := WeightedSample.compress (x i) (w.nonneg i) (w.total i)
      exact ⟨r, fun h' => False.elim (hi h')⟩
  choose p hp using h
  have he : ∀ᶠ i in L, ok i := hd.and hm
  refine ⟨p, he.mono fun i hi => (hp i hi).1, fun j => ?_⟩
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he] with i hi
  rw [Real.norm_eq_abs]
  exact (hp i hi).2 j

variable {u v : ℕ → ℕ} {c : ℕ} {U : Ultrafilter (Stage u v c)}

/-- Exact readings for the original means using a fixed number
of good representatives. Only the selected entries need to be
bounded separately on the good set. -/
theorem select_readings (hU : Tendsto Stage.world U.toFilter World.good)
    (hz : PreservesZero U (indices hU)) {B : ℕ → ℝ}
    (hd : ∀ᶠ i in indices hU, ∀ a b j, |x i a j - x i b j| ≤ B i)
    (hm : ∀ᶠ i in indices hU, w.loss G i < 1)
    (ht : Tendsto (fun i => w.loss G i * B i) (indices hU) (𝓝 0))
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ i in indices hU, ∀ a ∈ G i, |x i a j| ≤ C) :
    ∃ p : ∀ i, WeightedSample (Γ i) (Fintype.card D + 1),
      (∀ᶠ i in indices hU, ∀ a, (p i).index a ∈ G i) ∧
      ∀ j, Evaluates U (fun i => w.mean x i j) (fun q =>
        ∑ a, WeightedSample.stageWeight p q a *
          q.read (fun i => x i ((p i).index a) j)) := by
  obtain ⟨p, hp, he⟩ := w.select x G hd hm ht
  refine ⟨p, hp, fun j => ?_⟩
  refine Evaluates.replace hU ?_ hz (he j)
  refine WeightedSample.evaluates_mean p hU (X := fun i a => x i a j)
    (z := fun a q => q.read fun i => x i ((p i).index a) j) fun a => ?_
  obtain ⟨C, hC⟩ := hb j
  refine Evaluates.of_bound hU (B := C) ?_
  filter_upwards [hp, hC] with i hi hi'
  exact hi' _ (hi a)

end Population

end
end SectionConjecture.LogBound.MeasuredFlags
