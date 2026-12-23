import SectionConjecture.LogBound.Construction.Arithmetic
import SectionConjecture.LogBound.Construction.Replicas
import SectionConjecture.LogBound.Construction.Slots

/-!
# From a single survey to both comparisons

Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), §23.8
and erratum A-1. Select the cloud subsequences once. For the
retained schedule and amplitude, both calculations then use
the same marked lifts and target distances.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open Flags Realization

variable {s : Survey} {q : s.Schedule} {a : ∀ i, Rotation (q.experiment i)}
  {p h d R t : ℕ} [Fact p.Prime] {z : Regime} {F : Bands} {ε δ : ℝ}
  {u v : ℕ → ℕ} {g : Calibration q} {A : g.Amplitudes}

/-- Shared registers and marked lifts at one amplitude. Uniform
orders can be used for the jet calculation, and short digits for
the comparison. Neither choice depends on the replica or phase. -/
structure Family (p : ℕ) [Fact p.Prime] (z : Regime) (q : s.Schedule)
    (a : ∀ i, Rotation (q.experiment i)) (F : Bands) (ε : ℝ) (h d R t : ℕ)
    (u v : ℕ → ℕ) (δ : ℝ) {g : Calibration q} (A : g.Amplitudes) where
  K : Wires F ε h d q.scale
  fit : K.Fits u g.l
  D : Lifts h d
  reg : D.Regular g.l
  columns : Columns K D s.band u v R t g.l
  replicas : K.Short u g.l → ∀ η : ℝ, 0 < η →
    Nonempty (Replicas p z q a D A (δ / 100 + η))

/-- On this family charge the jet ranks, recover the disks and
evaluate the signed rows at the selected unit tuple. -/
theorem Family.calculations (w : Family p z q a F ε h d R t u v δ A) :
    Nonempty (Realization.Calculations p q a F ε h d R t u v δ A) := by
  refine ⟨w.K, w.fit, w.D, w.reg, w.columns.geometry, fun hs η hη => ?_⟩
  obtain ⟨B⟩ := w.replicas hs η hη
  exact B.atScale

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W}

/-- The joint input before choosing a cloud subsequence. The
analytic regime and the arithmetic price lists are fixed. For
each schedule of this very experiment choose its calibration
before the amplitude, then provide both calculations together. -/
structure Blueprint (p : ℕ) [Fact p.Prime] (band : Scales.Band)
    (x : Scales.Rounded K α W) (F : Bands) (ε : ℝ) (h d R t : ℕ) (δ : ℝ) where
  z : Regime
  P : Sampling.Plan band x
  arithmetic : Arithmetic P
  stages : ∀ sel, P.Selected sel →
    ∀ r : (P.experiments sel).s.Schedule, ∃ b : Fields (Register.schedule r x),
    ∀ A : b.E.calibration.Amplitudes,
      (∀ᶠ i in b.L.toFilter,
        Calibration.Usable (r := Register.schedule r x) b.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log ((Register.retained r x).k i))
        b.L.toFilter atTop →
      Nonempty (Family p z (Register.schedule r x) ((P.experiments sel).retained r)
        F ε h d R t (Register.retained r x).k (Register.retained r x).depth δ A)

/-- Select a single experiment using the original price bounds.
The later schedule sees exactly the retained outcomes and rotations. -/
theorem Blueprint.prepare (B : Blueprint p band x F ε h d R t δ) (hε : 0 < ε) :
    Nonempty (Preparation p band x h d R t (F.common.levels ε) F.exponent δ) := by
  obtain ⟨sel, hs, he⟩ := B.P.select B.arithmetic.estimates
  refine (B.P.experiments sel).prepare he hε ?_
  intro r
  obtain ⟨b, hb⟩ := B.stages sel hs r
  refine ⟨b, fun A hu ht => ?_⟩
  obtain ⟨w⟩ := hb A hu ht
  exact w.calculations

end
end SectionConjecture.LogBound.Construction
