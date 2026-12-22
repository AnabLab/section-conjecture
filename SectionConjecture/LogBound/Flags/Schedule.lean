import SectionConjecture.LogBound.Flags.Amplitude
import SectionConjecture.LogBound.Flags.Experiment
import SectionConjecture.LogBound.Scales.Range

/-!
# From arithmetic row means to a simultaneous schedule

§23, proof of Theorem 19.1, from (23.1)–(23.3) to the geometric choices.
Only a finite list of normalized row means is bounded at a time. The
arithmetic cloud threshold can depend on the replica. In particular,
no union over replica numbers, windows, markings or sheets is taken.

The schedule fixes an arithmetic sequence, including a free ultrafilter
at each scale. It makes no geometric choices.
-/

open Filter MeasureTheory ProbabilityTheory Topology

namespace SectionConjecture.LogBound.Flags

noncomputable section

/-- A contribution of one of (23.1)–(23.3) or Lemma 22.4 to a mean
error divided by its allowance. The constant can depend on the whole
finite list. The extra power of the window count is allowed by §23.5. -/
structure Row (B : Scales.Band) (k : ℕ → ℝ) where
  a : ℕ → ℝ
  s : ℕ → ℝ
  x : ℕ → ℝ
  u : ℕ → ℝ
  P : ℕ → ℝ
  coeff : ℝ
  small : Tendsto u atTop (𝓝 0)
  windows : ∃ C, ∀ᶠ i in atTop, |P i| ≤ C * k i ^ B.δ
  range : ∀ᶠ i in atTop, B.admits (a i) (s i) ∧ x i ∈ B.rowExponents (a i) (s i)

variable {B : Scales.Band} {k : ℕ → ℝ}

/-- The scalar upper bound after counting thresholds but before taking
the arithmetic cloud limit. -/
def Row.bound (r : Row B k) (i : ℕ) : ℝ :=
  r.coeff * (r.P i ^ 2 * k i ^ (r.x i + r.u i))

/-- Uniform decay across the allowed range of exponents. -/
theorem Row.vanishes (r : Row B k) (hk : Tendsto k atTop atTop) :
    Tendsto r.bound atTop (𝓝 0) := by
  obtain ⟨_, hp⟩ := r.windows
  unfold bound
  simpa only [mul_zero] using
    (B.row_vanishes hk r.small hp r.range).const_mul r.coeff

/-- The failure set is covered by the Markov tests for finitely
many nonnegative random variables. The first term is the contribution
of the cloud exceptions, including the finite template tests. -/
def Experiment.Moments (e : Experiment) (b j : ℕ) {n : ℕ} (bound : Fin n → ℝ)
    (ε : ℝ) : Prop :=
  ∃ (bad : e.Θ × e.Y b → ℝ) (cost : Fin n → e.Θ × e.Y b → ℝ),
    Integrable bad (e.μ ⊗ₘ e.κ b) ∧ (∀ r, Integrable (cost r) (e.μ ⊗ₘ e.κ b)) ∧
    (∀ᵐ z ∂(e.μ ⊗ₘ e.κ b), 0 ≤ bad z ∧ (∀ r, 0 ≤ cost r z) ∧
      (z ∈ e.fail b j → 1 ≤ bad z ∨ ∃ r, 1 ≤ cost r z)) ∧
    (∫ z, bad z ∂(e.μ ⊗ₘ e.κ b)) ≤ ε ∧
    ∀ r, (∫ z, cost r z ∂(e.μ ⊗ₘ e.κ b)) ≤ bound r

/-- Joint first-moment bound in the application of Lemma 23.2. Only
the marked averages need to be measurable and integrable. -/
theorem Experiment.Moments.mass {e : Experiment} {b j n : ℕ} {bound : Fin n → ℝ} {ε : ℝ}
    (h : e.Moments b j bound ε) :
    (e.μ ⊗ₘ e.κ b).real (e.fail b j) ≤ ε + ∑ r, bound r := by
  obtain ⟨bad, cost, ib, ic, hcover, hb, hc⟩ := h
  have hsum := fun r (_ : r ∈ Finset.univ) => ic r
  rw [← integral_indicator_one (e.measurable b j)]
  refine le_trans (integral_mono_ae ((integrable_const _).indicator (e.measurable b j))
    (ib.add (integrable_finsetSum _ hsum)) ?_) ?_
  · filter_upwards [hcover] with z hz
    have h0 := Finset.sum_nonneg (s := Finset.univ) (fun r _ => hz.2.1 r)
    change (e.fail b j).indicator (1 : e.Θ × e.Y b → ℝ) z ≤ bad z + ∑ r, cost r z
    by_cases h : z ∈ e.fail b j
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      rcases hz.2.2 h with ht | ⟨r, hr⟩
      · exact ht.trans (le_add_of_nonneg_right h0)
      · exact hr.trans ((Finset.single_le_sum (fun i _ => hz.2.1 i)
          (Finset.mem_univ r)).trans (le_add_of_nonneg_left hz.1))
    · rw [Set.indicator_of_notMem h]
      exact add_nonneg hz.1 h0
  · simp only [Pi.add_apply]
    rw [integral_add ib (integrable_finsetSum _ hsum), integral_finsetSum _ hsum]
    exact add_le_add hb (Finset.sum_le_sum fun r _ => hc r)

/-- The experiments indexed by the scale and the depth of a finite
list in §23.8. Admissibility includes the divisibility and size
conditions that may have to be imposed before using the list. -/
structure Survey where
  band : Scales.Band
  scale : ℕ → ℕ
  asc : StrictMono scale
  cap : ℕ → ℕ
  unbounded : Tendsto cap atTop atTop
  admissible : ℕ → ℕ → Prop
  test : ℕ → ℕ → Experiment

namespace Survey

variable (s : Survey)

/-- Estimates at each fixed depth. Both the size of the list and
the row constants are chosen before the scale. At fixed scale the
row bounds hold for every replica in the cloud limit. -/
def Estimates : Prop :=
  ∀ m, ∃ (n : ℕ) (r : Fin n → Row s.band (fun i => s.scale i)),
    ∀ᶠ i in atTop, s.admissible i m ∧
      ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop,
        (s.test i m).Moments b j (fun z => (r z).bound i) ε

/-- At each fixed list depth one obtains a sparse failure event for
all sufficiently large scales. No simultaneous cloud threshold is needed. -/
theorem sparse (h : s.Estimates) (m : ℕ) :
    ∀ᶠ i in atTop, s.admissible i m ∧ (s.test i m).Sparse := by
  obtain ⟨n, r, hr⟩ := h m
  have ht : Tendsto (fun i => ∑ z, (r z).bound i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun z _ => (r z).vanishes
        (tendsto_natCast_atTop_atTop.comp s.asc.tendsto_atTop))
  filter_upwards [hr, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8)] with i hi ht'
  refine ⟨hi.1, fun j => ?_⟩
  filter_upwards [hi.2 j (1 / 8) (by norm_num)] with b hb
  exact hb.mass.trans (by linarith)

/-- One increasing sequence of valid scales and growing lists. At
each such scale the same phase, markings and ultrafilter are used
by all the successful replicas, before forming the Hodge grids. -/
structure Schedule where
  index : ℕ → ℕ
  asc : StrictMono index
  depth : ℕ → ℕ
  grows : Tendsto depth atTop atTop
  retained : ∀ i, depth i ≤ s.cap (index i)
  valid : ∀ i, s.admissible (index i) (depth i)
  result : ∀ i, (s.test (index i) (depth i)).Outcome

/-- §23.8, through the end of the application of Lemma 23.2
(`lem:orbit`). Exhaust the lists slowly, then fix arithmetic data. -/
theorem schedule (h : s.Estimates) : Nonempty s.Schedule := by
  obtain ⟨m, hm, ht, hs⟩ := Amplitude.diagonal s.unbounded
    (P := fun i m => s.admissible i m ∧ (s.test i m).Sparse) (s.sparse h)
  obtain ⟨f, hf, hv⟩ := extraction_of_frequently_atTop hs.frequently
  exact ⟨⟨f, hf, m ∘ f, ht.comp hf.tendsto_atTop, fun i => hm (f i),
    fun i => (hv i).1, fun i => ((s.test _ _).outcome (hv i).2).some⟩⟩

/-- The literal scale k at each selected index. In the hot bound
of §17 the denominator must remain log k after passing to a subsequence. -/
def Schedule.scale {s : Survey} (r : s.Schedule) (i : ℕ) := s.scale (r.index i)

/-- The selected scales are still strictly increasing. -/
theorem Schedule.strictMono {s : Survey} (r : s.Schedule) : StrictMono r.scale :=
  s.asc.comp r.asc

/-- All replicas at this stage use the same increasing lists. -/
def Schedule.experiment {s : Survey} (r : s.Schedule) (i : ℕ) :=
  s.test (r.index i) (r.depth i)

end Survey
end
end SectionConjecture.LogBound.Flags
