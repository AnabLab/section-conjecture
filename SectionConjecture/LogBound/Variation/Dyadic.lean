import SectionConjecture.LogBound.Variation.Holes

/-!
# The same amplitude works on every eligible sequence

Equation (21.1), §23.8, [A, G.12 and H.9] and erratum A-1,
steps 1–4. The energy part of the preparation is simultaneous
over the entire family at each scale.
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

open Flags Amplitude RetainedTests
variable {e b : ℕ → ℝ} {D : ℝ}

/-- The precondition attached to a precision on the actual
grid. Angular data and the choice of lifts play no role here. -/
def Prepared (K : LogScale B.U) (W : Square B t) (N d : ℕ)
    (a c C D : ℝ) (e : ℕ → ℝ) (i n : ℕ) : Prop :=
  ∃ h : FieldBudget N W d i (Real.exp (C * K.height i)) (e i),
    ∀ (s : Pure N d) (J : Region) (r : Cover s J) (x y : ℍ),
      s.g.area.real Set.univ ≤ a → Straits s.U (s.p x) (s.p y) c (K.height i) →
      ∀ z : Values (r.edge h x y),
        (z.field D (K.height i)).error (K.height i) / dyadic n + dyadic n ≤ 2 * dyadic n

/-- The extra requirement is admissible at every fixed
precision. This is the place where the degree cancels. -/
theorem prepare (h : Simultaneous K W N d a c C D e b)
    (hb : Tendsto b B.U (𝓝 0)) (n : ℕ) :
    ∀ᶠ i in B.U, Prepared K W N d a c C D e i n := by
  have hp : 0 < dyadic n := by unfold dyadic; positivity
  filter_upwards [h, hb.eventually (ge_mem_nhds (mul_pos hp hp)),
    K.grows.eventually_gt_atTop 1] with i hi hs hk
  obtain ⟨hf, -, h₁⟩ := hi
  refine ⟨hf, ?_⟩
  intro s J r x y ha hd z
  have hu := h₁ s J r x y ha hd z
  let u := z.field D (K.height i)
  have hn : (0 : ℝ) < u.degree := by exact_mod_cast u.deg_pos
  have ht : 0 < K.height i * Real.log (K.height i) :=
    mul_pos (zero_lt_one.trans hk) (Real.log_pos hk)
  have h₂ : u.error (K.height i) ≤ b i := by
    unfold Flags.Holes.FieldEnergy.error
    apply (div_le_iff₀ (mul_pos hn ht)).mpr
    change u.modified / u.degree ≤ _ at hu
    linarith only [(div_le_iff₀ hn).mp hu]
  have h₃ := (div_le_iff₀ hp).mpr (h₂.trans hs)
  change u.error _ / _ + _ ≤ _
  linarith only [h₃]

/-- Impose all original scalar conditions as well as the
preparation condition on the same level. -/
def admissible (K : LogScale B.U) (W : Square B t) (N d : ℕ)
    (a c C D : ℝ) (e : ℕ → ℝ) (ok : ℕ → ℕ → Prop) (i n : ℕ) : Prop :=
  ok i n ∧ Prepared K W N d a c C D e i n

variable {ok keep : ℕ → ℕ → Prop}

/-- The requirement can be added before selecting the mode. -/
theorem fixed (h : Simultaneous K W N d a c C D e b)
    (hb : Tendsto b B.U (𝓝 0)) (ho : ∀ n, ∀ᶠ i in B.U, ok i n) (n : ℕ) :
    ∀ᶠ i in B.U, admissible K W N d a c C D e ok i n :=
  (ho n).and (prepare h hb n)

variable {S : Survey} {r : S.Schedule} {g : Calibration r} {A : g.Amplitudes} {u : ℕ → ℕ}

/-- On every sequence used for compactness the leakage bound
tends to zero for the original dyadic level and all choices of
fields, lifts and markings, including new choices at each scale. -/
theorem transfer (h : Sequence A (admissible K W N d a c C D e ok) keep u)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      ∃ f : FieldBudget N W d (u j) (Real.exp (C * K.height (u j))) (e (u j)),
      ∀ (s : Pure N d) (J : Region) (r : Cover s J) (x y : ℍ),
        s.g.area.real Set.univ ≤ a → Straits s.U (s.p x) (s.p y) c (K.height (u j)) →
        ∀ z : Values (r.edge f x y),
          (z.field D (K.height (u j))).error (K.height (u j)) / dyadic (A.m (u j)) +
            dyadic (A.m (u j)) ≤ δ := by
  have h₀ := h.small.const_mul 2
  rw [mul_zero] at h₀
  filter_upwards [h₀.eventually (ge_mem_nhds hδ)] with j hj
  obtain ⟨f, hf⟩ := ((h.scalar j).1 _ le_rfl).2
  exact ⟨f, fun s J r x y ha hd z => (hf s J r x y ha hd z).trans hj⟩

end
end SectionConjecture.LogBound.Variation
