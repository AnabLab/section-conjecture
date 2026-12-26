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

end SectionConjecture.LogBound.SeedEstimates
