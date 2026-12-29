import SectionConjecture.LogBound.SeedEstimates.ArmFace
import SectionConjecture.LogBound.SeedEstimates.CuspRail
import SectionConjecture.LogBound.TraceCharts.SheetAlgebras

/-!
# Specialization of the opened room on the common desk

Trmark 189–211. After reindexing, the root parameter still maps to
zero. The identity is on the localized ring, hence applies to every
loop based at the selected point.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open CuspLine TraceCharts.SheetAlgebras Polynomial

variable {A G R : Type} [CommRing A] [Group G] [CommRing R] {D : PuncturedLineData A}
    {F : Torsor D.B G} {c c' : A} {e e' : ℕ+} {J : Hall} {C : Cage J}

/-- Pull the actual central map back by the change of the base of
the room. Its effect is already determined on the polynomial ring. -/
theorem closed_rail (hc : C.cusp) (d : ℕ+)
    (r : Room c F e) (r' : Room c' F e') (φD : r.D ≃+* r'.D)
    (overX : φD.toRingHom.comp (algebraMap A[X] r.D) = algebraMap A[X] r'.D)
    (base : A →+* J.A) (j : r.D →+* (rooted C hc d).A)
    (hj : j.comp (algebraMap A[X] r.D) = rail C hc d base)
    (seed : J.A →+* R) {κ : A →+* R} (hκ : seed.comp base = κ)
    (clear : ClearOver D c' κ) :
    seed.comp ((rooted C hc d).base.comp j) = (central r' clear).comp φD.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (shade D c e))
  rw [RingHom.comp_assoc, RingHom.comp_assoc, hj, RingHom.comp_assoc, overX, central_rail]
  apply Polynomial.ringHom_ext
  · intro a
    exact (congrArg (seed.comp (rooted C hc d).base) (rail_C C hc d base a)).trans
      ((congrArg seed (rooted_passive hc d (base a))).trans
        ((RingHom.congr_fun hκ a).trans (eval₂_C κ (0 : R)).symm))
  · exact (congrArg (seed.comp (rooted C hc d).base) (rail_X C hc d base)).trans
      ((congrArg seed (rooted C hc d).zero).trans
        ((map_zero seed).trans (eval₂_X κ (0 : R)).symm))

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
