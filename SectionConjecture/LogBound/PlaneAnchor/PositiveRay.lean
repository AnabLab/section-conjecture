import SectionConjecture.LogBound.PlaneAnchor.StraightSection
import SectionConjecture.LogBound.PlaneAnchor.TurnCoordinates
import SectionConjecture.LogBound.PlaneAnchor.PlaneStarLift

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection

open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Jacobi
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MvPolynomial Filter
open scoped unitInterval Real Topology

local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice

/-- The real logarithm divided by `2πi` is a logarithmic coordinate of a positive real. -/
private lemma q_log {a : ℝ} (ha : 0 < a) :
    Puiseux.q ((Real.log a : ℂ) / (2 * π * Complex.I)) = a := by
  have h : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [Puiseux.q, mul_comm, div_mul_cancel₀ _ h, ← Complex.ofReal_exp, Real.exp_log ha]

/-- Positive reals tend to zero through nonzero complex numbers. -/
private lemma tendsto_ofReal_pos :
    Tendsto (fun w : ℝ => (w : ℂ)) (𝓝[>] 0) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Complex.ofReal_zero] at h
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hw).ne'

/-- The section edge at the start: the free coefficients and the time vanish. -/
private lemma start_eval {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type}
    [Finite τ] {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    [Finite ι] {P : PlaneChart S z F} (D : P.ZeroSection) (x : S.H.Pt) :
    (x.toRingHom.comp (P.sectionEdge D.ρ D.h0 D.s).base).comp P.p.toRingHom =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) 0) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · rw [eval₂Hom_C]
    change x.toRingHom (D.s.ψ (D.ρ (P.p (C r)))) = _
    rw [D.hρ, aeval_C, D.zero]
    exact congrArg x.toRingHom (aeval_C _ _)
  · rw [eval₂Hom_X']
    change x.toRingHom (D.s.ψ (D.ρ (P.p (X j)))) = _
    rw [D.hρ, aeval_X, D.zero]
    cases j with
    | none => exact (congrArg x.toRingHom (map_zero _)).trans (map_zero _)
    | some i => exact (congrArg x.toRingHom (aeval_X _ i)).trans (map_zero _)

/-- C2.5 of #2721, trperiod, Lemma `lem:gen`. Choose the actual section
ray together with a positive turn, using the same logarithm at every cut. -/
theorem positive_ray
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type} [Finite τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    [Finite ι] {P : PlaneChart S z F} (D : P.ZeroSection) (x : S.H.Pt) :
    ∀ᶠ w : ℝ in 𝓝[>] 0,
    ∃ d : MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) x.toRingHom,
      (∀ i : I, (d.ray.point i).comp P.p.toRingHom =
        eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) ((i : ℂ) * w))) ∧
      (∀ i : I, 0 < i → d.ray.z i = (Real.log ((i : ℝ) * w) : ℂ) / (2 * π * Complex.I)) ∧
      ContinuousOn d.ray.z (Set.Ioi 0) ∧
      (∀ i : I, 0 < i → P.coords (P.star.U.H.loc (d.lift i)) =
        eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i)))) ∧
      (∀ i : I, 0 < i → ∀ j : I, eval₂ x.toRingHom
        (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i + (j : ℂ)))) F ≠ 0) ∧
      ∃ (t : P.star.U.H.Mark) (γ : Path (d.lift 1) t),
        P.star.U.H.loc (d.lift 1) = P.star.U.H.loc t ∧
        ∀ j, P.coords (P.star.U.H.loc (γ j)) = eval₂Hom x.toRingHom
          (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z 1 + (j : ℂ)))) := by
  -- A disc around the origin of the time axis on which `F` does not vanish.
  have hF : eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) 0) F ≠ 0 := by
    let := P.p.toRingHom.toAlgebra
    have := P.away
    rw [← start_eval D x]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map
      (x.toRingHom.comp (P.sectionEdge D.ρ D.h0 D.s).base)).ne_zero
  have hc : Continuous fun c : ℂ => eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) c) F := by
    refine FaceLocation.continuous_eval (S := S) (b := fun _ : ℂ => x)
      (v := fun c => axis₀ (0 : τ → ℂ) c) continuous_const (fun i => ?_) F
    cases i with
    | none => exact continuous_id
    | some j => exact continuous_const
  obtain ⟨r, hr, hdisc⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.continuousAt.eventually_ne hF)
  have disc {c : ℂ} (hc : ‖c‖ < r) : eval₂ x.toRingHom (axis₀ (0 : τ → ℂ) c) F ≠ 0 :=
    hdisc c (by simpa only [Metric.mem_ball, dist_zero_right] using hc)
  filter_upwards [tendsto_ofReal_pos.eventually (straight D x), self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with w hst hw hwr
  have hw : (0 : ℝ) < w := hw
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (Real.log w : ℂ) / (2 * π * Complex.I) := ⟨_, rfl⟩
  have hqu : Puiseux.q u = w := by
    rw [hu]
    exact q_log hw
  -- The outer circle on the punctured chart, and a mark over its start.
  let V (t : I) : Option τ → ℂ := axis₀ (0 : τ → ℂ) (Node.turnParameter w t)
  have hV : Continuous V := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact (Node.turnParameter (w : ℂ)).continuous
    | some j => exact continuous_const
  have hnorm (t : I) : ‖Node.turnParameter (w : ℂ) t‖ = w := by
    rw [Node.norm_turnParameter, Complex.norm_real, Real.norm_of_nonneg hw.le]
  have htime (t : I) : V t none ≠ 0 := by
    change Node.turnParameter (w : ℂ) t ≠ 0
    rw [← norm_pos_iff, hnorm]
    exact hw
  obtain ⟨y, hy, hb, hX⟩ := P.lift_vertical x V hV htime
    (fun t => disc ((hnorm t).trans_lt hwr))
  have hyc (t : I) : P.coords (y t) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Node.turnParameter w t)) :=
    (FaceLocation.coords_eq_iff P (y t) x 0 _).mpr
      ⟨hb t, fun j => hX t (some j), hX t none⟩
  obtain ⟨v, hv⟩ := P.star.U.H.surjective (y 0)
  have hvc : P.coords (P.star.U.H.loc v) = eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) w) := by
    rw [hv, hyc, Node.turnParameter_zero]
  obtain ⟨d, hv', hu', hpt, hz⟩ := hst u v hqu hvc
  -- The logarithm along the ray.
  have hzi (i : I) (hi : 0 < i) :
      d.ray.z i = (Real.log ((i : ℝ) * w) : ℂ) / (2 * π * Complex.I) := by
    have hi' : (0 : ℝ) < i := unitInterval.coe_pos.mpr hi
    rw [hz ⟨i, hi⟩, hu, Real.log_mul hi'.ne' hw.ne', Complex.ofReal_add]
    ring
  have hqi (i : I) (hi : 0 < i) : Puiseux.q (d.ray.z i) = (i : ℂ) * w := by
    rw [hzi i hi, q_log (mul_pos (unitInterval.coe_pos.mpr hi) hw), Complex.ofReal_mul]
  refine ⟨d, hpt, hzi, ?_, fun i hi => ?_, fun i hi j => ?_, ?_⟩
  · -- Continuity of the logarithm on the positive part.
    have hlog : ContinuousOn (fun t : I => u + (Real.log (t : ℝ) : ℂ) / (2 * π * Complex.I))
        (Set.Ioi 0) := by
      refine continuousOn_const.add (ContinuousOn.div_const ?_ _)
      refine Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.comp continuous_subtype_val.continuousOn fun t ht => ?_)
      exact (unitInterval.coe_pos.mpr ht).ne'
    exact hlog.congr fun t ht => hz ⟨t, ht⟩
  · -- The coordinates of the marks along the positive part.
    have hl : P.coords (P.star.U.H.loc (d.lift i)) = (d.ray.point i).comp P.p.toRingHom := by
      rw [d.loc i hi]
      exact RingHom.ext fun f => rfl
    rw [hqi i hi, ← hpt i]
    exact hl
  · -- Every circle of radius at most `w` stays in the disc.
    rw [Node.q_turn (hqi i hi) j]
    refine disc ?_
    rw [Node.norm_turnParameter, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg i.2.1, Real.norm_of_nonneg hw.le]
    exact (mul_le_of_le_one_left hw.le i.2.2).trans_lt hwr
  · -- Lift the outer circle starting at the terminal mark of the ray.
    have h0 : (⟨y, hy⟩ : C(I, P.star.U.H.Pt)) 0 = P.star.U.H.loc (d.lift 1) := by
      rw [hv']
      exact hv.symm
    let Γ := P.star.U.H.covering.liftPath ⟨y, hy⟩ (d.lift 1) h0
    have hΓ (j : I) : P.star.U.H.loc (Γ j) = y j :=
      congrFun (P.star.U.H.covering.liftPath_lifts ⟨y, hy⟩ (d.lift 1) h0) j
    have hy01 : y 0 = y 1 := by
      apply P.coords_inj
      rw [hyc, hyc, Node.turnParameter_zero, Node.turnParameter_one]
    refine ⟨Γ 1, ⟨Γ, P.star.U.H.covering.liftPath_zero ⟨y, hy⟩ (d.lift 1) h0, rfl⟩, ?_,
      fun j => ?_⟩
    · rw [hΓ, ← hy01, hv', hv]
    · change P.coords (P.star.U.H.loc (Γ j)) = _
      rw [hΓ, hyc, hu', Node.q_turn hqu j]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection
