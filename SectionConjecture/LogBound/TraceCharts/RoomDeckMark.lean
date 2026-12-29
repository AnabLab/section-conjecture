import SectionConjecture.LogBound.TraceCharts.RoomSail

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.RoomMarks

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

/-- Continue the two central sheets to the same punctured point. A
specified change of sheet at the start reads as that same change of
frame at the tip, even if the peg vanishes at the start. -/
theorem deck_after_sail {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
    [ConnectedSpace (PrimeSpectrum r.D)]
    (g : G) (σ : r.E →ₐ[r.D] r.E) (η : r.M →+* r.M)
    (extend : ∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ x))
    (take : ∀ f : F, η (r.take f) = r.take (F.act g⁻¹ f))
    {x y : r.D →+* ℂ} (p : _root_.Path x y) (s t : Sol x r.E)
    (start : s.comp σ = t)
    (hs : EtalePathAction.sol (sail p) s r.peg ≠ 0)
    (ht : EtalePathAction.sol (sail p) t r.peg ≠ 0) :
    F.push g (mark r (EtalePathAction.sol (sail p) s).toRingHom hs) =
      mark r (EtalePathAction.sol (sail p) t).toRingHom ht := by
  have tip : EtalePathAction.sol (sail p) t = (EtalePathAction.sol (sail p) s).comp σ := by
    rw [← start, EtalePathAction.sol_comp]
  have frame : punct r (EtalePathAction.sol (sail p) t).toRingHom ht =
      (punct r (EtalePathAction.sol (sail p) s).toRingHom hs).comp η := by
    have := r.away
    refine IsLocalization.ringHom_ext (Submonoid.powers r.peg) (RingHom.ext fun z => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, extend, punct_algebraMap,
      punct_algebraMap, Sol.coe_toRingHom, Sol.coe_toRingHom, tip, Sol.comp_apply]
  refine RingHom.ext fun f => ?_
  rw [Torsor.push_apply, mark, mark, RingHom.comp_apply, RingHom.comp_apply, frame,
    RingHom.comp_apply, take]

end SectionConjecture.LogBound.TraceCharts.RoomMarks
