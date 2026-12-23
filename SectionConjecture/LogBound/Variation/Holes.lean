import SectionConjecture.LogBound.Variation.Band

/-!
# The uniform two-hole energy estimate on a Hodge grid

Erratum A-1, step 1 for (21.1), Appendix A and §23.8.
Combine [A, Theorem G.12] with [A, Lemma H.9]. The list of
fields and vertices may be specified after the estimate.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {B : Batch ℕ} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t}

open RetainedTests.Hole TopologicalSpace Metric
variable [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]
  [∀ i, (B.arena i).Spry] {d : ℕ} {a C c k : ℝ}

omit [Digit] in
/-- Increase a separation exponent to the common exponent
also used for the Lipschitz estimate. -/
theorem straits {U : Opens ℂ} {x y : ℂ} (h : Straits U x y c k)
    (hk : 0 ≤ k) (hc : c ≤ C) : Straits U x y C k := by
  have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc) hk)
  exact ⟨(ball_subset_ball e).trans h.ball_left, (ball_subset_ball e).trans h.ball_right,
    e.trans h.sep⟩

/-- All covers, endpoint choices and common bands are allowed.
The upper bound is for the actual upstairs raw fee divided by
the degree. The cost coefficient e is in the original units
per unit of area. -/
def Simultaneous (K : LogScale B.U) (W : Square B t) (N d : ℕ)
    (a c C D : ℝ) (e b : ℕ → ℝ) : Prop :=
  ∀ᶠ i in B.U, ∃ h : FieldBudget N W d i (Real.exp (C * K.height i)) (e i),
    0 ≤ b i ∧ ∀ (s : Pure N d) (J : Region) (r : Cover s J) (x y : ℍ),
      s.g.area.real Set.univ ≤ a → Straits s.U (s.p x) (s.p y) c (K.height i) →
      ∀ z : Values (r.edge h x y),
        (z.field D (K.height i)).modified / Nat.card (deck r.r.b) ≤
          b i * (K.height i * Real.log (K.height i)) / 2

/-- The grid and rank bound determine the variation constants.
The hole depth is then fixed, independently of centres, paths
and markings. The resulting vanishing coefficient works on
every admissible edge at the scale, including the recentered
states on any common band. -/
theorem uniform_energy (ha : 0 ≤ a) (c : ℝ) (hP : Vec.Matches P)
    (h : LineBudget P K N W B.U) (d : ℕ) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 < C ∧
      Tendsto (fun i => e i / (Real.log (K.height i) / K.height i)) B.U (𝓝 0) ∧
      ∀ᶠ D in atTop, ∃ b : ℕ → ℝ, Tendsto b B.U (𝓝 0) ∧ Simultaneous K W N d a c C D e b := by
  obtain ⟨C, e, hc, hn, ht, hf⟩ := coefficients hP h d
  refine ⟨C, e, hc, ht, ?_⟩
  have hi := K.grows.eventually_gt_atTop 1
  have hp : ∀ᶠ i in B.U, 0 < Real.log (K.height i) / K.height i :=
    hi.mono fun i hv => div_pos (Real.log_pos hv) (zero_lt_one.trans hv)
  filter_upwards [RetainedTests.Hole.depth (max c C)] with D hD
  obtain ⟨b, hb, h₀⟩ := RetainedTests.Hole.raw ha hD K.grows ht
    (hp.mono fun i hu => div_nonneg (hn i) hu.le)
  refine ⟨b, hb, ?_⟩
  filter_upwards [hi, hp, hf, h₀] with i hk hlog hg hs
  refine ⟨hg, hs.1, ?_⟩
  intro s J r x y harea hdist z
  have hk₀ := (zero_lt_one.trans hk).le
  exact hs.2 (r.edge hg x y) z
    (r.bounds hg (straits hdist hk₀ (le_max_left _ _)) harea
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hk₀))
      (le_of_eq (div_mul_cancel₀ _ hlog.ne').symm))

/-- The same conclusion follows from the standard core of
the pinned Hodge grid construction. -/
theorem on_grid [Arena.Facts] (ha : 0 ≤ a) (c : ℝ) (hP : Vec.Matches P)
    {speed : ℕ → ℝ} (h : Grid.Core P K N speed W) (d : ℕ) :
    ∃ (C : ℝ) (e : ℕ → ℝ), 0 < C ∧
      Tendsto (fun i => e i / (Real.log (K.height i) / K.height i)) B.U (𝓝 0) ∧
      ∀ᶠ D in atTop, ∃ b : ℕ → ℝ, Tendsto b B.U (𝓝 0) ∧ Simultaneous K W N d a c C D e b :=
  uniform_energy ha c hP (inputs h).1 d

end
end SectionConjecture.LogBound.Variation
