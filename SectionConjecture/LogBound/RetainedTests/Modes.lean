import SectionConjecture.LogBound.RetainedTests.Uniform
import SectionConjecture.LogBound.RetainedTests.Centres

/-!
# A common energy test before the replica thresholds

Erratum A-1, steps 1–3 and Appendix A, Proposition A.1
(`prop:ucal`). Add a uniform condition at each fixed level
to the scalar conditions of §23.8.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceMetric Arena Schanuel.Circuit Schanuel.CAT
open Filter Topology TopologicalSpace Metric
open scoped UpperHalfPlane
open Flags Holes

namespace Hole

open Amplitude

variable {a C D : ℝ} {l : Filter ℕ} {K E : ℕ → ℝ}

/-- The same level must control every possible label field
with these original estimates, including fields listed later. -/
def Mode (C D k a e : ℝ) (n : ℕ) : Prop :=
  ∀ [Digit] (v : Edge) (z : Values v), v.Bounds C k a e →
    (z.field D k).error k / dyadic n + dyadic n ≤ 2 * dyadic n

/-- Each fixed precision eventually works for all the fields
at once. Thus this requirement can be imposed *before* the
common dyadic mode is chosen. -/
theorem mode (ha : 0 ≤ a) (hd : Adequate C D)
    (hk : Tendsto K l atTop) (he : Tendsto E l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ E i)
    (n : ℕ) : ∀ᶠ i in l, Mode C D (K i) a (E i) n := by
  obtain ⟨b, hb, hu⟩ := uniform ha hd hk he hn
  have hp : 0 < dyadic n := by unfold dyadic; positivity
  filter_upwards [hu, hk.eventually_gt_atTop 1, hb.eventually (ge_mem_nhds (mul_pos hp hp))]
    with i hi hk' hs
  intro digit v z h
  have h₀ := (hi.2 v z h).trans hs
  rw [← z.error D hk'] at h₀
  linarith only [(div_le_iff₀ hp).mpr h₀]

variable {w : Survey} {r : w.Schedule} {g : Calibration r} {A : g.Amplitudes}
  {ok keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}

/-- Simultaneously retain the original scalar prerequisites
and all the energy tests, without changing the filter. -/
def levels (C D a : ℝ) (K E : ℕ → ℝ) (ok : ℕ → ℕ → Prop) (i n : ℕ) : Prop :=
  ok i n ∧ Mode C D (K i) a (E i) n

/-- The same amplitude works on every subsequence used to
verify the boundary comparison. Neither labels nor centres
occur in the choice of the level. -/
theorem leakage (h : Sequence A (levels C D a K E ok) keep s)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ [Digit] (v : Edge) (z : Values v),
      v.Bounds C (K (s i)) a (E (s i)) →
        (z.field D (K (s i))).error (K (s i)) / dyadic (A.m (s i)) + dyadic (A.m (s i)) ≤ δ := by
  have h₁ := h.small.const_mul 2
  rw [mul_zero] at h₁
  filter_upwards [h₁.eventually (ge_mem_nhds hδ)] with i hi
  intro digit v z hv
  exact (((h.scalar i).1 _ le_rfl).2 v z hv).trans hi

/-- Every original scalar condition up to the dyadic mode
is still available. -/
theorem restrict (h : Sequence A (levels C D a K E ok) keep s) :
    Sequence A ok keep s :=
  ⟨h.mono, h.ready,
    fun i => ⟨fun n hn => ((h.scalar i).1 n hn).1, (h.scalar i).2⟩, h.retained⟩

end Hole

end
end SectionConjecture.LogBound.RetainedTests
