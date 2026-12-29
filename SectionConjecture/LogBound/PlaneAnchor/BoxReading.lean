import SectionConjecture.LogBound.PlaneAnchor.Collar
import SectionConjecture.LogBound.PlaneAnchor.Crossing

/-!
# Waist and crossing integrals in one nodal box

Use the diagonal coefficient and primitive of the *same* germ for
every crossing and every turn. The waist is oriented by increasing
argument of the first coordinate. A crossing moves from the first
axis towards the second axis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set Filter Metric Topology MeasureTheory

variable {ι : Type} [Fintype ι]

/-- A logarithmic coefficient and its primitive valid together on a box. -/
structure Split (f : (ι → ℂ) × ℂ × ℂ → ℂ) where
  r : ℝ
  pos : 0 < r
  A : (ι → ℂ) × ℂ → ℂ
  Q : (ι → ℂ) × ℂ × ℂ → ℂ
  form : AnalyticOnNhd ℂ f (ball 0 r)
  prim : AnalyticOnNhd ℂ Q (ball 0 r)
  coeff : ∀ z ∈ ball (0 : (ι → ℂ) × ℂ × ℂ) r, AnalyticAt ℂ A (z.1, z.2.1 * z.2.2)
  eqn : ∀ z ∈ ball (0 : (ι → ℂ) × ℂ × ℂ) r,
    f z = A (z.1, z.2.1 * z.2.2) + fderiv ℂ Q z (0, z.2.1, -z.2.2)

variable {f : (ι → ℂ) × ℂ × ℂ → ℂ}

/-- Shrink the germ from the collar decomposition to one positive radius. -/
theorem exists_split (hf : AnalyticAt ℂ f 0) : Nonempty (Split f) := by
  obtain ⟨A, Q, hA, hQ, e⟩ := collar f hf
  have c : Tendsto (fun z : (ι → ℂ) × ℂ × ℂ => (z.1, z.2.1 * z.2.2)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun z : (ι → ℂ) × ℂ × ℂ => (z.1, z.2.1 * z.2.2)) := by fun_prop
    simpa [show ((0 : ι → ℂ), (0 : ℂ)) = 0 by rfl] using h.tendsto 0
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually_analyticAt.and
    (hQ.eventually_analyticAt.and ((c.eventually hA.eventually_analyticAt).and e)))
  exact ⟨r, hr, A, Q, fun z hz => (h z hz).1, fun z hz => (h z hz).2.1,
    fun z hz => (h z hz).2.2.1, fun z hz => (h z hz).2.2.2⟩

/-- The scalar integral along the logarithmic interpolation with increment L. -/
def reading (f : (ι → ℂ) × ℂ × ℂ → ℂ) (p : ι → ℂ) (a b L : ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, L * f (p, traverse a b L t)

namespace Split

variable (D : Split f) {p : ι → ℂ} {a b L : ℂ}

/-- The box uses the maximum of the three coordinate norms. -/
lemma inside (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) :
    (p, a, b) ∈ ball 0 D.r := by
  simpa [mem_ball_zero_iff, Prod.norm_def] using And.intro hp (And.intro ha hb)

/-- A logarithmic interpolation stays in the box for nonpositive real increment. -/
lemma along (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) (hl : L.re ≤ 0) :
    MapsTo (fun t : ℝ => (p, traverse a b L t)) (Icc 0 1) (ball 0 D.r) := by
  intro t ht
  obtain ⟨_, hu, hv⟩ := traverse_bounds a b L hl ht
  exact D.inside hp (hu.trans_lt ha) (hv.trans_lt hb)

/-- The crossing integral exists on the closed time interval. -/
lemma integrable (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) (hl : L.re ≤ 0) :
    IntervalIntegrable (fun t => L * f (p, traverse a b L t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_const.mul (D.form.continuousOn.comp
    (by unfold traverse; fun_prop) (D.along hp ha hb hl))

/-- Integrate the exact part between the two ends of the crossing. -/
theorem read (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) (hl : L.re ≤ 0) :
    reading f p a b L = L * D.A (p, a * b * Complex.exp L) +
      D.Q (p, a * Complex.exp L, b) - D.Q (p, a, b * Complex.exp L) := by
  have h := D.along hp ha hb hl
  refine crossing p a b L _ f D.Q
    (D.form.continuousOn.comp (by unfold traverse; fun_prop) h)
    (fun t ht => (D.prim _ (h ht)).differentiableAt) ?_
  intro t ht
  rw [← (traverse_bounds a b L hl ht).1]
  exact D.eqn _ (h ht)

/-- A positive waist loop reads the diagonal coefficient times 2πi. -/
theorem waist (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) :
    reading f p a b (2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * D.A (p, a * b) := by
  rw [D.read hp ha hb (by simp), Complex.exp_two_pi_mul_I, mul_one, mul_one, mul_one,
    add_sub_cancel_right]

/-- Adding a turn to a crossing adds the waist on the same fibre. -/
theorem turn (hp : ‖p‖ < D.r) (ha : ‖a‖ < D.r) (hb : ‖b‖ < D.r) (hl : L.re ≤ 0) :
    reading f p a b (L + 2 * Real.pi * Complex.I) =
      reading f p a b L + reading f p a (b * Complex.exp L) (2 * Real.pi * Complex.I) := by
  have he : ‖b * Complex.exp L‖ ≤ ‖b‖ := by
    rw [norm_mul, Complex.norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hl)
  rw [D.read hp ha hb (by simpa using hl), D.read hp ha hb hl, D.waist hp ha (he.trans_lt hb),
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← mul_assoc a b]
  ring

end Split
end SectionConjecture.LogBound.PlaneAnchor.Node
