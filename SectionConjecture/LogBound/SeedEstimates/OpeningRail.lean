import SectionConjecture.LogBound.SeedEstimates.ClosedTransfer
import SectionConjecture.LogBound.MarkedCharts.OpeningFrame

/-!
# Fix the opening frame of the original ticket

Trmark 194–212 and 370–395. Start at the closed point of this full
room, open in its prescribed root and compare with the full level of
the table there. Neither the measured embedding nor the displacement
is used in choosing the initial change of frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open Matrix OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems EtalePathAction
open HodgeBounds PuiseuxBounds MarkedCharts TraceCharts

local instance openingRailDigit : Digit := ⟨2, Nat.prime_two⟩

variable {A W : Type} [CommRing A] [CommRing W] {E : Edge A W}
    {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    {D : PuncturedLineData A} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    {S : Bottom} {M : MarkedChart S}
    (a : TableLevel M D F) (r : Room S.c M.F M.e)
    (rail : Polynomial S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (j : r.D →+* E.A) (hj : j.comp (algebraMap (Polynomial S.A) r.D) = rail)

include root hj in
/-- At the face of the chart the root vanishes and the remaining
coordinates are the original coordinates of the issued table. -/
theorem along_face (x : A →+* ℂ)
    (start : (x.comp E.base).comp (rail.comp Polynomial.C) = x.comp a.base.toRingHom) :
    ((x.comp E.base).comp j).comp (algebraMap (Polynomial S.A) r.D) =
      Polynomial.eval₂RingHom (x.comp a.base.toRingHom) 0 := by
  rw [RingHom.comp_assoc, hj]
  refine Polynomial.ringHom_ext (fun b => ?_) ?_
  · exact (RingHom.congr_fun start b).trans (Polynomial.eval₂_C ..).symm
  · simp [root, E.zero]

include root hj in
/-- The actual closed sheet lies above the start of the opening. -/
theorem at_closed_point (x : A →+* ℂ) (σ : qbar →+* ℂ) (δ : r.E →+* qbar)
    (base : (x.comp E.base).comp (rail.comp Polynomial.C) = x.comp a.base.toRingHom)
    (hδ : r.Over M.q δ) (start : x.comp a.base.toRingHom = σ.comp M.q) :
    (x.comp E.base).comp j = (σ.comp δ).comp (algebraMap r.D r.E) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (shade S.C S.c M.e))
  rw [along_face a r rail root j hj x base, start]
  change _ = (σ.comp δ).comp r.rail
  rw [RingHom.comp_assoc, show δ.comp r.rail = _ from hδ]
  apply Polynomial.ringHom_ext <;> simp

include root hj in
/-- Open above the given full sheet. The matrix at this point
absorbs the prefix on the right before any measured return. -/
theorem initial_frame (cusp : S.c ∈ S.C.holes)
    (m : D.B →+* W)
    (base : ∀ b, m (a.line (algebraMap S.A S.C.B b)) = E.loc (rail (Polynomial.C b)))
    (coord : m (a.line S.C.w) = E.loc (rail (Polynomial.C S.c + Polynomial.X ^ M.e.val)))
    (u : W →+* ℂ) {x : D.B →+* ℂ} (endpt : u.comp m = x)
    (s : Sol (u.comp (E.loc.comp j)) r.E) (v : Sol x F.A) (P : GL I ℤ_[2]) :
    ∃ B : GL I ℤ_[2], ∃ hs, (F.push (ArithmeticSystem.toDigitRing n (B * P⁻¹))
      v.toRingHom).comp a.read.toRingHom = RoomMarks.mark r s.toRingHom hs := by
  have reads (t : Polynomial S.A) : s (r.rail t) = u (E.loc (rail t)) :=
    (s.commutes _).trans (congrArg (u.comp E.loc) (RingHom.congr_fun hj t))
  have hs : s r.peg ≠ 0 := by
    have unit : IsUnit (E.loc E.t) := by
      let := E.loc.toAlgebra
      have : IsLocalization.Away E.t W := E.away
      exact IsLocalization.Away.algebraMap_isUnit E.t
    rw [Room.peg, reads, notch, ite_eq_left cusp, root]
    exact (unit.map u).ne_zero
  obtain ⟨B, hB⟩ := a.opening_frame r s.toRingHom hs v
    (fun b => (RingHom.congr_fun endpt.symm _).trans
      ((congrArg u (base b)).trans (reads _).symm))
    ((RingHom.congr_fun endpt.symm _).trans ((congrArg u coord).trans (reads _).symm)) P
  exact ⟨B, hs, hB⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
