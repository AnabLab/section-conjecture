import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
import SectionConjecture.LogBound.PlaneAnchor.StripLift

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval Real

/-- Mark the punctured radial segment from its prescribed endpoint,
retaining the chosen logarithm and all the points of the segment. -/
theorem marked_segment {R : Type} [CommRing R] {U : Hall} (e : Edge R U.A)
    (x : R →+* ℂ) (p : C(I, e.A →+* ℂ)) (h0 : p 0 = x.comp e.base)
    (z : ℂ) (ht : ∀ t : I, p t e.t = (t : ℝ) * Puiseux.q z)
    (u : C(↥(Set.Ioi (0 : I)), U.Pt))
    (hu : ∀ t, p t.val = (u t).toRingHom.comp e.loc)
    (v : U.Mark) (hv : U.loc v = u ⟨1, (zero_lt_one : (0 : I) < 1)⟩) :
    ∃ d : MarkedRay U e x, d.lift 1 = v ∧ d.ray.z 1 = z ∧
      (∀ t, d.ray.point t = p t) ∧
      ∀ t : ↥(Set.Ioi (0 : I)), U.loc (d.lift t.val) = u t ∧
        d.ray.z t.val = z + Real.log (t.val : ℝ) / (2 * π * Complex.I) := by
  -- The positive part of the unit interval is the convex set `(0, 1]` of `ℝ`.
  let S : Set ℝ := Set.Ioc 0 1
  let b : S := ⟨1, zero_lt_one, le_rfl⟩
  have : ContractibleSpace S := (convex_Ioc (0 : ℝ) 1).contractibleSpace ⟨b, b.2⟩
  have : LocallyPathConnectedSpace S := (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  let g : C(S, ↥(Set.Ioi (0 : I))) := ⟨fun y ↦ ⟨⟨y.1, y.2.1.le, y.2.2⟩, y.2.1⟩, by fun_prop⟩
  obtain ⟨F, ⟨hF1, hF⟩, -⟩ := U.covering.existsUnique_continuousMap_lifts (u.comp g) b v hv
  -- At `0` the lift takes the value `v`.
  let m : I → U.Mark := fun t ↦ if h : 0 < t then F ⟨t, h, t.2.2⟩ else v
  have hm (t : ↥(Set.Ioi (0 : I))) : m t = F ⟨t.1.1, t.2, t.1.2.2⟩ := dite_eq_left t.2
  have hmu (t : ↥(Set.Ioi (0 : I))) : U.loc (m t) = u t := by
    rw [hm]
    exact congrFun hF ⟨t.1.1, t.2, t.1.2.2⟩
  have hpos (t : I) (h : p t e.t ≠ 0) : (0 : ℝ) < t := by
    refine lt_of_le_of_ne t.2.1 fun h' ↦ h ?_
    rw [ht, ← h', Complex.ofReal_zero, zero_mul]
  have hloc (t : I) (h : 0 < t) : p t = (U.eval (m t)).comp e.loc :=
    (hu ⟨t, h⟩).trans (congrArg (fun y : U.Pt ↦ y.toRingHom.comp e.loc) (hmu ⟨t, h⟩).symm)
  refine ⟨⟨⟨p, fun t ↦ z + Real.log (t : ℝ) / (2 * π * Complex.I)⟩, m, ?_, hloc,
    ⟨h0, hloc 1 zero_lt_one, p.continuous, ?_, fun t h ↦ ?_⟩⟩,
    (dite_eq_left zero_lt_one).trans hF1, by simp, fun _ ↦ rfl, fun t ↦ ⟨hmu t, rfl⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun t : ↥(Set.Ioi (0 : I)) ↦ F ⟨t.1.1, t.2, t.1.2.2⟩ := by fun_prop
    exact hc.congr fun t ↦ (hm t).symm
  · refine continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.comp continuous_subtype_val.continuousOn ?_)).div_const _)
    exact fun t h ↦ (hpos t h).ne'
  · show Puiseux.q (z + Real.log (t : ℝ) / (2 * π * Complex.I)) = p t e.t
    rw [ht, Puiseux.q_add, Puiseux.q, Puiseux.q, mul_div_cancel₀ _ Complex.two_pi_I_ne_zero,
      ← Complex.ofReal_exp, Real.exp_log (hpos t h), mul_comm]

end SectionConjecture.LogBound.PlaneAnchor.Transport
