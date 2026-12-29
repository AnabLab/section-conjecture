import SectionConjecture.LogBound.SeedEstimates.LegFrames
import SectionConjecture.LogBound.SeedCategory.DetectorPair
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TaylorExpansion

/-!
# The Taylor matrix of a marked leg

For #2721, generation step 6 and the image-node input of (M3).
In horizontal de Rham coordinates at the return, the analytic leg frame
has the Taylor matrix of the formal transport with the same velocity.
This comparison has no height hypothesis on the mark.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric Availability Filter PowerSeries FlagGeneration.GeometricDetection
open scoped Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
  {B : BoundaryPair E ι} {n : Type} [DecidableEq n] [Fintype n]

/-- A formal line on the face specializes to the Taylor expansion of the
chosen analytic lift. The formal point is determined by the coordinates
and constants because the face is a principal open. -/
theorem leg_expansion (y : B.D.Mark) (a : ι → ℂ) (h : Glass (leg B y a) 0)
    (hy : ∀ᶠ t in 𝓝 (0 : ℂ), center B (leg B y a t) = center B y + t • a)
    (τ : B.D.A →+* ℂ⟦X⟧)
    (hc : ∀ b : E, τ (algebraMap E B.D.A b) = C (B.D.eval y (algebraMap E B.D.A b)))
    (hx : ∀ i, τ (B.face.X i) = C (B.D.eval y (B.face.X i)) + X * C (a i)) :
    h.expansion = τ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers B.face.poly)
  apply MvPolynomial.ringHom_ext
  · intro b
    change h.expansion (B.face.alg (MvPolynomial.C b)) = τ (B.face.alg (MvPolynomial.C b))
    have eb : B.face.alg (MvPolynomial.C b) = algebraMap E B.D.A b := B.face.alg.commutes b
    rw [eb, hc]
    apply ((h.hum _).eq_iff (HasTaylorGerm.const _)).mpr
    exact Eventually.of_forall fun t =>
      ((B.D.loc (leg B y a t)).commutes b).trans ((B.D.loc y).commutes b).symm
  · intro i
    change h.expansion (B.face.X i) = τ (B.face.X i)
    rw [hx]
    apply ((h.hum _).eq_iff ((HasTaylorGerm.const _).add
      (HasTaylorGerm.self.mul (HasTaylorGerm.const _)))).mpr
    exact hy.mono fun t ht => congrFun ht i

/-- A normalized period with the given connection has the power series
transport of that connection. The initial position is the identity. -/
private theorem solution_taylor (W : FormalTransport ℂ n)
    (U V : ℂ → Matrix n n ℂ) (h₀ : U 0 = 1)
    (dU : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt U (U z * V z) z)
    (hV : HasTaylorMatrix V W.ω) : HasTaylorMatrix U W.P := by
  obtain ⟨A,hA⟩ := HasTaylorMatrix.ofAnalytic (f := U) (by
    intro i j
    exact DifferentiableOn.analyticAt (s := {z | HasDerivAt U (U z * V z) z})
      (fun _ hz =>
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hz i) j).differentiableAt.differentiableWithinAt) dU)
  suffices A = W.P by rwa [← this]
  refine IVP.unique ?_ W.ode ?_
  · ext i j : 1
    refine ((hA i j).deriv.eq_iff (hA.mul hV i j)).mpr ?_
    exact dU.mono fun z hz => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hz i) j).deriv
  · rw [hA.cc, h₀, W.init]

variable [Tangent.Current]

/-- Identification before pairing, separately on each arm. -/
theorem leg_taylor [HodgeMetric.Rules] {Y : HodgeEstimate n} {d : ℕ} {u : ℝ}
    (h : Y.Good d) {y : Y.B.D.Mark} (hr : Y.Ready y u)
    (a : Y.ι → ℂ) (ha : ‖a‖ ≤ Real.exp u)
    (τ : Y.B.D.A →+* ℂ⟦X⟧)
    (hc : ∀ b : Y.B.D.E, τ (algebraMap Y.B.D.E Y.B.D.A b) =
      C (Y.B.D.eval y (algebraMap Y.B.D.E Y.B.D.A b)))
    (hx : ∀ i, τ (Y.B.face.X i) = C (Y.B.D.eval y (Y.B.face.X i)) + X * C (a i))
    (W : FormalTransport ℂ n)
    (hg : W.G = Y.g.map (τ.comp Y.B.base.ψ))
    (hw : W.ω = ∑ i, C (a i) • (Y.V.ω (some i)).map (τ.comp Y.B.base.ψ)) :
    HasTaylorMatrix (fun z => ((Y.c.P y)⁻¹).val * legFrame Y y a z) W.M := by
  have nb := h.neighborhood hr ha
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), center Y.B (leg Y.B y a t) = center Y.B y + t • a ∧
      ContinuousAt (leg Y.B y a) t := by
    have hzero : ‖(0 : ℂ)‖ < Real.exp (-(Y.K * u)) := by simpa using Real.exp_pos _
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzero] with t ht
    exact ⟨(nb t ht).1, (nb t ht).2.1⟩
  have glass : Glass (leg Y.B y a) 0 :=
    ⟨ev.self_of_nhds.2, (slice_leg y a 0 ev.self_of_nhds.2 (ev.mono fun _ e => e.1)).hol⟩
  have reg (b : Y.B.A) :
      HasTaylorGerm (fun z => faceVal Y.B (leg Y.B y a z) b) (τ (Y.B.base.ψ b)) := by
    rw [← leg_expansion y a glass (ev.mono fun _ e => e.1) τ hc hx]
    exact glass.hum _
  let U (z : ℂ) := ((Y.c.P y)⁻¹).val * (Y.c.P (leg Y.B y a z)).val
  let V (z : ℂ) := ∑ i, a i • (Y.V.ω (some i)).map (faceVal Y.B (leg Y.B y a z))
  have hV : HasTaylorMatrix V W.ω := by
    rw [hw]
    intro i j
    simp only [V, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact HasTaylorGerm.sum fun l => (HasTaylorGerm.const _).mul (reg _)
  have hU : HasTaylorMatrix U W.P := by
    apply solution_taylor W U V _ _ hV
    · simp only [U, leg_zero, Units.inv_mul]
    · have hzero : ‖(0 : ℂ)‖ < Real.exp (-(Y.K * u)) := by simpa using Real.exp_pos _
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hzero] with z hz
      exact (h.dance hr ha hz).deriv
  have hG : HasTaylorMatrix (fun z => Y.frame (leg Y.B y a z)) W.G := by
    rw [hg]
    exact fun i j => reg (Y.g i j)
  simpa only [U, legFrame, HodgeEstimate.walk, FormalTransport.M, Matrix.mul_assoc] using hU.mul hG

namespace CircleSeed.GeometricTree.Detector

open FlagGeneration OAI.NumberTheory.Transcendence.Groups
open Period GrowthBounds SeedCategory FormalFlags

variable [HodgeMetric.Rules] {Z : SystemData} {N : FI} {Y : HodgeEstimate N}
    {H : Hall} {w : DetectorData Z Y} {f : Pass H Z.X.H} {i : Y.ι} {c : H.A}
    {d : ℕ} {u : ℝ}

open scoped Classical in
/-- At an actual return, after removing the period matrix in its Betti
frame, the Taylor series is the active detector matrix. -/
theorem Ray.active_taylor (r : Ray w f i c) (s : H.Mark)
    (h : Y.Good d) (hr : Y.Ready ((w.j.comp f).lift s) u)
    (ha : ‖(Pi.single i (H.eval s c) : Y.ι → ℂ)‖ ≤ Real.exp u) :
    let y := (w.j.comp f).lift s
    HasTaylorMatrix (fun z => ((Y.c.P y)⁻¹).val * legFrame Y y (Pi.single i (H.eval s c)) z)
      (r.active ℂ (H.eval s)).M := by
  dsimp only
  apply leg_taylor h hr _ ha ((PowerSeries.map (H.eval s)).comp r.line)
  · intro b
    rw [RingHom.comp_apply, r.constants, PowerSeries.map_C, Pass.eval_lift]
    rfl
  · intro j
    rw [RingHom.comp_apply, Pass.eval_lift]
    by_cases hj : j = i
    · subst j
      rw [r.along, map_add, map_mul, PowerSeries.map_X, PowerSeries.map_C,
        PowerSeries.map_C, Pi.single_eq_same]
      rfl
    · rw [r.fixed j hj, PowerSeries.map_C, Pi.single_eq_of_ne hj, map_zero, mul_zero, add_zero]
      rfl
  · rfl
  · rw [Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same]; rfl
    · intro j hj
      rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]

/-- On the other arm the initial mark and frame are unchanged and
the connection in the zero direction vanishes. -/
theorem idle_taylor (w : DetectorData Z Y) (f : Pass H Z.X.H) (s : H.Mark)
    (h : Y.Good d) (hr : Y.Ready ((w.j.comp f).lift s) u) :
    let y := (w.j.comp f).lift s
    HasTaylorMatrix (fun z => ((Y.c.P y)⁻¹).val * legFrame Y y 0 z)
      (idle w f ℂ (H.eval s)).M := by
  dsimp only
  apply leg_taylor h hr _ (by simpa using (Real.exp_pos u).le)
    (PowerSeries.C.comp (Y.B.D.eval ((w.j.comp f).lift s)))
  · intro b
    rfl
  · intro j
    simp
  · rw [Pass.eval_lift]
    rfl
  · simp [idle]

end CircleSeed.GeometricTree.Detector
end SectionConjecture.LogBound.SeedEstimates
