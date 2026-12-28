import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcSamples
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SegmentDerivative

/-!
# Adapted frames of the limiting Hodge flag along straight legs

Addendum, the moving system (D2, M3) and Proposition `prop:disks` at a complex centre (#2721,
row T7b). Along a straight leg `leg B y a` on the face, the limiting Hodge flag of a boundary
variation is `push (c.P z · g(z)) (std e)` (`HodgeEstimate.Good.dance`). These are the analytic
inputs of an `AnalyticFrame` at such a centre: the derivative of the adapted frame and Griffiths
transversality in that frame. Griffiths transversality at boundary points comes from OAI's
`GeometricDetection.low_any`.

* `leg_hasDerivAt`, `leg_frame_hasDerivAt`: the derivative of a regular function, and of the face
  frame `g(z)`, along a straight leg is `∑ i, a i • ∂ᵢ g(z)`.
* `leg_adapted_hasDerivAt`: the derivative of the adapted frame `c.P z · g(z)`.
* `leg_lowers`: in the adapted frame the connection in the direction `a` lowers the Hodge degree by
  at most one.
* `legFrame_uniform_ball` gives one radius and one bound at depth `u` for all ready centres and
  directions of norm at most `exp u`. The bound controls the frame, inverse, derivative and
  displacement from the centre. `legFrame_uniform` specializes this to a fixed direction.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric KaehlerDifferential Filter
open scoped Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  {B : BoundaryPair E ι} {n : Type} [DecidableEq n] [Fintype n]

/-- The derivative of a regular function along a straight leg on the face. -/
theorem leg_hasDerivAt (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (hc : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in 𝓝 s, center B (leg B y a t) = center B y + t • a) (f : B.A) :
    HasDerivAt (fun t => faceVal B (leg B y a t) f)
      (∑ i, a i * faceVal B (leg B y a s) (B.partialD (some i) f)) s := by
  have h := slice_leg y a s hc hy
  have d := h.unshift (fun x => B.D.eval x (B.base.ψ f)) _ (h.plot.der (B.base.ψ f))
  have hit (i : ι) : h.plot.hit (D ℚ _ (B.face.X i)) = a i := by
    refine h.hit i (a i) ?_
    have e : HasDerivAt (fun t => center B y i + t * a i) (a i) s := by
      simpa using ((hasDerivAt_id' s).mul_const (a i)).const_add (center B y i)
    exact e.congr_of_eventuallyEq (hy.mono fun _ eq => congrFun eq i)
  rw [B.face.eval_form h.plot.hit] at d
  convert d using 1
  · rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  classical
  rw [Plain.dx_apply, hit, Plain.coord_D, smul_eq_mul, mul_comm, h.plot_zero, B.chain,
    Fintype.sum_option]
  simp only [B.base_X, splice, Plain.partialD_X]
  simp [faceVal, Hall.eval]
  exact Or.inl rfl

omit [DecidableEq n] in
/-- The derivative of the face frame along a straight leg. -/
theorem leg_frame_hasDerivAt (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (hc : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in 𝓝 s, center B (leg B y a t) = center B y + t • a) (g : Matrix n n B.A) :
    HasDerivAt (fun t => g.map (faceVal B (leg B y a t)))
      (∑ i, a i • (g.map (B.partialD (some i))).map (faceVal B (leg B y a s))) s := by
  refine hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
  convert leg_hasDerivAt y a s hc hy (g j k) using 1
  · rfl
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- Griffiths transversality of the limiting Hodge flag along a straight leg on the face: in the
adapted frame, the connection in the direction `a` lowers the Hodge degree by at most one. -/
theorem leg_lowers {V : PeriodVariation B n} (hV : V.Good) {g : Matrix n n B.A} {e : n → ℤ}
    (hg : V.Adapts g e) (z : B.D.Mark) (u : IsUnit (g.map (faceVal B z))) (a : ι → ℂ)
    {r t : n} (hrt : e r < e t - 1) :
    ((g.map (faceVal B z))⁻¹ * ((∑ i, a i • (V.ω (some i)).map (faceVal B z)) *
      g.map (faceVal B z) + ∑ i, a i • (g.map (B.partialD (some i))).map (faceVal B z))) r t
      = 0 := by
  have l (i : ι) := FlagGeneration.GeometricDetection.low_any hV hg
    (B.base.pt (B.D.loc z)) u i hrt
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, ← smul_add, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  exact mul_eq_zero_of_right _ (l i)

/-- The derivative of the adapted frame `c.P · g` of the limiting Hodge flag along a straight
leg on the face. -/
theorem leg_adapted_hasDerivAt [Tangent.Current] {V : PeriodVariation B n} {b : NearbyMark B}
    (c : BoundaryVariation b V) (y : B.D.Mark) (a : ι → ℂ) (s : ℂ)
    (hc : ContinuousAt (leg B y a) s)
    (hy : ∀ᶠ t in 𝓝 s, center B (leg B y a t) = center B y + t • a) (g : Matrix n n B.A) :
    HasDerivAt (fun t => (c.P (leg B y a t)).val * g.map (faceVal B (leg B y a t)))
      ((c.P (leg B y a s)).val *
        ((∑ i, a i • (V.ω (some i)).map (faceVal B (leg B y a s))) *
          g.map (faceVal B (leg B y a s)) +
        ∑ i, a i • (g.map (B.partialD (some i))).map (faceVal B (leg B y a s)))) s := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc]
  open scoped Matrix.Norms.Operator in
  exact (c.leg_derivative y a s hc hy).mul (leg_frame_hasDerivAt y a s hc hy g)

open Availability Metric

omit [DecidableEq n] in
/-- Submultiplicativity of the entrywise norm, up to the size of the matrices. -/
theorem norm_mul_le_card (A B : Matrix n n ℂ) :
    ‖A * B‖ ≤ Fintype.card n * (‖A‖ * ‖B‖) := by
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖A i k * B k j‖ ≤ ∑ _k : n, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
          (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp

section Uniform
variable [Tangent.Current]

/-- The adapted frame of the limiting Hodge flag along the walk from `y` in the direction `a`. -/
noncomputable def legFrame (X : HodgeEstimate n) (y : X.B.D.Mark) (a : X.ι → ℂ) (s : ℂ) :
    Matrix n n ℂ :=
  (X.c.P (X.walk y a s)).val * X.frame (X.walk y a s)

variable {X : HodgeEstimate n} {d : ℕ}

/-- A single radius and bound work for every direction in the ball and every centre
ready at depth `u`. In particular the direction may be evaluated at the chosen centre, as
in the spread of the arc data ([M] 4870–4886, trwindow 25–59). -/
theorem legFrame_uniform_ball (h : X.Good d) (u : ℝ) :
    ∃ r > 0, ∃ C : ℝ, ∀ y, X.Ready y u → ∀ a : X.ι → ℂ, ‖a‖ ≤ Real.exp u → ∀ s, ‖s‖ < r →
      DifferentiableAt ℂ (legFrame X y a) s ∧ IsUnit (legFrame X y a s) ∧
      ‖legFrame X y a s‖ ≤ C ∧ ‖(legFrame X y a s)⁻¹‖ ≤ C ∧
      ‖deriv (legFrame X y a) s‖ ≤ C ∧
      (∀ i j, X.e i < X.e j - 1 → ((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s) i j = 0) ∧
      ‖legFrame X y a s - legFrame X y a 0‖ ≤ C * ‖s‖ := by
  obtain ⟨R, hR, eR⟩ : ∃ R : ℝ, 0 < R ∧ R = Real.exp (-(X.K * u)) := ⟨_, Real.exp_pos _, rfl⟩
  set C₀ : ℝ := Fintype.card n * (Real.exp (X.K * u) * Real.exp (X.K * u)) with hC₀
  refine ⟨R / 2, by positivity, max C₀ (C₀ / (R / 4)), fun y hy a ha => ?_⟩
  have nb := h.neighborhood hy ha
  -- facts on the whole disc of radius `R`
  have near (s : ℂ) (hs : ‖s‖ < R) := nb s (eR ▸ hs)
  have der (s : ℂ) (hs : ‖s‖ < R) := by
    obtain ⟨st, c, -, -, -, -, -⟩ := near s hs
    have ev : ∀ᶠ t in 𝓝 s, center X.B (leg X.B y a t) = center X.B y + t • a := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hs] with t ht
      exact (near t ht).1
    exact leg_adapted_hasDerivAt X.c y a s c ev X.g
  have bound (s : ℂ) (hs : ‖s‖ < R) :
      IsUnit (legFrame X y a s) ∧ ‖legFrame X y a s‖ ≤ C₀ ∧ ‖(legFrame X y a s)⁻¹‖ ≤ C₀ := by
    obtain ⟨-, -, -, unit, fr, cost, -⟩ := near s hs
    have hP := (X.c.P (leg X.B y a s)).isUnit
    have fr₁ := (le_max_left _ _).trans fr
    have fr₂ := (le_max_right _ _).trans fr
    have p₁ := (le_max_left _ _).trans cost
    have p₂ := (le_max_right _ _).trans cost
    have p₃ : ‖(X.c.P (leg X.B y a s)).val⁻¹‖ ≤ Real.exp (X.K * u) := by
      rw [← Matrix.coe_units_inv]; exact p₂
    have e₀ : 0 ≤ Real.exp (X.K * u) := (Real.exp_pos _).le
    refine ⟨hP.mul unit, ?_, ?_⟩
    · refine (norm_mul_le_card _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul p₁ fr₁ (norm_nonneg _) e₀) (by positivity)
    · rw [legFrame, Matrix.mul_inv_rev]
      refine (norm_mul_le_card _ _).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul fr₂ p₃ (norm_nonneg _) e₀) (by positivity)
  suffices pt : ∀ s, ‖s‖ < R / 2 →
      DifferentiableAt ℂ (legFrame X y a) s ∧ IsUnit (legFrame X y a s) ∧
      ‖legFrame X y a s‖ ≤ max C₀ (C₀ / (R / 4)) ∧
      ‖(legFrame X y a s)⁻¹‖ ≤ max C₀ (C₀ / (R / 4)) ∧
      ‖deriv (legFrame X y a) s‖ ≤ max C₀ (C₀ / (R / 4)) ∧
      ∀ i j, X.e i < X.e j - 1 → ((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s) i j = 0 by
    intro s hs
    obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := pt s hs
    refine ⟨p₁, p₂, p₃, p₄, p₅, p₆, ?_⟩
    have m := (convex_ball (0 : ℂ) (R / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun t ht => (pt t (mem_ball_zero_iff.mp ht)).1)
      (fun t ht => (pt t (mem_ball_zero_iff.mp ht)).2.2.2.2.1)
      (mem_ball_self (by positivity)) (mem_ball_zero_iff.mpr hs)
    simpa using m
  intro s hs
  have hsR : ‖s‖ < R := hs.trans (by linarith)
  obtain ⟨unit, b₁, b₂⟩ := bound s hsR
  have dd : DifferentiableOn ℂ (legFrame X y a) (ball 0 R) := fun t ht =>
    (der t (mem_ball_zero_iff.mp ht)).differentiableAt.differentiableWithinAt
  have hρ : 0 < R / 4 := by positivity
  have sub : closedBall s (R / 4) ⊆ ball 0 R := fun t ht => by
    rw [mem_closedBall, dist_eq_norm] at ht
    rw [mem_ball_zero_iff]
    calc ‖t‖ = ‖(t - s) + s‖ := by rw [sub_add_cancel]
      _ ≤ ‖t - s‖ + ‖s‖ := norm_add_le _ _
      _ < R := by linarith
  have cauchy : ‖deriv (legFrame X y a) s‖ ≤ C₀ / (R / 4) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_ fun t ht => ?_
    · exact (dd.mono (closure_ball s hρ.ne' ▸ sub)).diffContOnCl
    · exact (bound t (mem_ball_zero_iff.mp (sub (sphere_subset_closedBall ht)))).2.1
  refine ⟨(der s hsR).differentiableAt, unit, b₁.trans (le_max_left _ _),
    b₂.trans (le_max_left _ _), cauchy.trans (le_max_right _ _), fun i j hij => ?_⟩
  obtain ⟨-, -, -, fu, -, -, -⟩ := near s hsR
  have hd : HasDerivAt (legFrame X y a) _ s := der s hsR
  have hP : IsUnit (X.c.P (leg X.B y a s)).val.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (X.c.P _).isUnit
  have key : (legFrame X y a s)⁻¹ * deriv (legFrame X y a) s =
      (X.g.map (faceVal X.B (leg X.B y a s)))⁻¹ *
        ((∑ i, a i • (X.V.ω (some i)).map (faceVal X.B (leg X.B y a s))) *
          X.g.map (faceVal X.B (leg X.B y a s)) +
        ∑ i, a i • (X.g.map (X.B.partialD (some i))).map (faceVal X.B (leg X.B y a s))) := by
    rw [show deriv (legFrame X y a) s = _ from hd.deriv]
    change ((X.c.P (leg X.B y a s)).val * X.g.map (faceVal X.B (leg X.B y a s)))⁻¹ * _ = _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (_ + _),
      Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  refine (congrArg (fun M : Matrix n n ℂ => M i j) key).trans ?_
  exact leg_lowers h.periodVariation h.adapts _ fu a hij

/-- Uniform analytic bounds for the adapted frame along the walks from a family of centres with a
common depth. -/
theorem legFrame_uniform (h : X.Good d) {W : Set X.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X.Ready y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) :
    ∃ r > 0, ∃ C : ℝ, ∀ y ∈ W, ∀ s, ‖s‖ < r →
      DifferentiableAt ℂ (legFrame X y a) s ∧ IsUnit (legFrame X y a s) ∧
      ‖legFrame X y a s‖ ≤ C ∧ ‖(legFrame X y a s)⁻¹‖ ≤ C ∧
      ‖deriv (legFrame X y a) s‖ ≤ C ∧
      (∀ i j, X.e i < X.e j - 1 → ((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s) i j = 0) ∧
      ‖legFrame X y a s - legFrame X y a 0‖ ≤ C * ‖s‖ := by
  obtain ⟨r, hr0, C, hC⟩ := legFrame_uniform_ball h u
  exact ⟨r, hr0, C, fun y hy => hC y (hr y hy) a ha⟩

end Uniform

end SectionConjecture.LogBound.SeedEstimates
