import SectionConjecture.LogBound.PlaneAnchor.PlaneStarLift
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route

/-!
# Lifting a radial segment in the plane pencil

For C2.16 of #2920, work on one disk where the denominator stays nonzero.
The ambient and punctured paths then agree at each positive time, as needed
to apply the endpoint marking of #4965.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent MvPolynomial Filter
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open scoped Topology unitInterval

/-- Realize the straight time segment at fixed base and free coefficients
in the ambient chart and, at positive times, in its punctured part. -/
theorem PlaneChart.plane_segment
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F)
    (s : S.H.Pt) (G : τ → ℂ)
    (hF : eval₂Hom s.toRingHom (OAI.AlgebraicGeometry.ZilberPink.Transport.splice G 0) F ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ (p : C(I, P.Y.A →+* ℂ))
      (u : C(↥(Set.Ioi (0 : I)), P.star.U.H.Pt)),
      (∀ t : I, (p t).comp P.p.toRingHom = eval₂Hom s.toRingHom
        (OAI.AlgebraicGeometry.ZilberPink.Transport.splice G ((t : ℂ) * w))) ∧
      ∀ t : ↥(Set.Ioi (0 : I)), p t.val = (u t).toRingHom.comp P.star.loc.ψ := by
  let g (v : ℂ) : MvPolynomial (Option τ) S.A →+* ℂ := eval₂Hom s.toRingHom (splice G v)
  have hg (f : MvPolynomial (Option τ) S.A) : Continuous fun v => g v f := by
    refine FaceLocation.continuous_eval (S := S) (b := fun _ : ℂ => s) (v := splice G)
      continuous_const (fun i => ?_) f
    cases i with
    | none => exact continuous_id
    | some j => exact continuous_const
  have hopen : IsOpen {v : ℂ | g v F ≠ 0} := isOpen_ne_fun (hg F) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hF)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hr),
    self_mem_nhdsWithin] with w hw hw₀
  have hne : w ≠ 0 := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hw₀
  let v (t : I) : ℂ := (t : ℂ) * w
  have hv : Continuous v :=
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const
  have hFv (t : I) : g (v t) F ≠ 0 := by
    apply hball
    rw [mem_ball_zero_iff]
    change ‖(t : ℂ) * w‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) t.2.2).trans_lt (mem_ball_zero_iff.mp hw)
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let q (t : I) : P.Y.A →+* ℂ := IsLocalization.Away.lift F (hFv t).isUnit
  have hq (t : I) : (q t).comp P.p.toRingHom = g (v t) :=
    IsLocalization.Away.lift_comp F (hFv t).isUnit
  have hc : Continuous q := by
    refine continuous_points.mpr (continuous_of_away F q fun f => ?_)
    change Continuous fun t => ((q t).comp P.p.toRingHom) f
    simp only [hq]
    exact (hg f).comp hv
  let V (t : ↥(Set.Ioi (0 : I))) := splice G (v t.val)
  have hV : Continuous V := by
    refine continuous_pi fun i => ?_
    cases i with
    | none => exact hv.comp continuous_subtype_val
    | some j => exact continuous_const
  have htime (t : ↥(Set.Ioi (0 : I))) : V t none ≠ 0 := by
    have ht : 0 < (t.val : ℝ) := unitInterval.coe_pos.mpr t.2
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hne
  obtain ⟨u, hu, hb, hi⟩ := P.lift_vertical s V hV htime (fun t => hFv t.val)
  refine ⟨⟨q, hc⟩, ⟨u, hu⟩, hq, fun t => ?_⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers F)
  change (q t.val).comp P.p.toRingHom = P.coords (u t)
  rw [hq]
  exact ((FaceLocation.coords_eq_iff P (u t) s G (v t.val)).mpr
    ⟨hb t, fun j => hi t (some j), hi t none⟩).symm

end SectionConjecture.LogBound.PlaneAnchor
