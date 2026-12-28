import SectionConjecture.LogBound.SeedEstimates.RootFace
import SectionConjecture.LogBound.TraceCharts.SheetExtension
import SectionConjecture.LogBound.TraceCharts.BlockRooms

/-!
# Specialization of the nominated sheet through the horizontal face

Trmark 188–215. Restrict the same room to the root section, first
over the base and then at any point of the translated cover. The
formal lift at that point recovers its prescribed sheet on all
room functions. This construction precedes the local embeddings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TraceCharts SheetAlgebras

variable {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)

/-- The common base of the normalized zero fibre. -/
def faceBase : S.A →+* (L.r.E ⧸ L.faceIdeal) :=
  (Ideal.Quotient.mk L.faceIdeal).comp (L.r.rail.comp Polynomial.C)

variable (c : ClearOver S.C S.c (RingHom.id S.A))

/-- The quotient map lies over the central specialization of the localized base. -/
theorem face_central :
    (Ideal.Quotient.mk L.faceIdeal).comp (algebraMap L.r.D L.r.E) =
      L.faceBase.comp (central L.r c) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (shade S.C S.c M.e))
  rw [RingHom.comp_assoc _ _ L.faceBase, central_rail]
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply L.faceBase, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · rw [RingHom.comp_apply L.faceBase, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- The normalized sheet as a factor on the zero-root fibre. -/
def faceSheet : Sol L.faceBase (Sheet L.r c) :=
  (solEquiv L.r c L.faceBase).symm
    ⟨Ideal.Quotient.mk L.faceIdeal, RingHom.congr_fun (L.face_central c)⟩

/-- On a regular room function the factor map is the quotient map. -/
@[simp] theorem faceSheet_res (x : L.r.E) :
    L.faceSheet c (res L.r c x) = Ideal.Quotient.mk L.faceIdeal x := by
  rw [← solEquiv_apply, faceSheet, Equiv.apply_symm_apply]
  rfl

/-- The first reading is taken at the original marked centre. -/
def facePoint : Sol M.q (Sheet L.r c) :=
  ⟨(MvPowerSeries.constantCoeff.comp L.faceTaylor).comp (L.faceSheet c).toRingHom, fun a => by
    change MvPowerSeries.constantCoeff (L.faceTaylor
      (L.faceSheet c (algebraMap S.A (Sheet L.r c) a))) = _
    rw [Sol.commutes, faceBase, RingHom.comp_apply, RingHom.comp_apply, L.faceTaylor_base]
    exact (U.isTaylor_taylor M.q).1 a⟩

/-- The face evaluation is the constant coefficient of the given lift. -/
@[simp] theorem facePoint_res (x : L.r.E) :
    L.facePoint c (res L.r c x) = MvPowerSeries.constantCoeff (L.δ x) := by
  change MvPowerSeries.constantCoeff (L.faceTaylor (L.faceSheet c (res L.r c x))) = _
  rw [faceSheet_res, faceTaylor_centre]

variable (U M) (r : Room S.c M.F M.e) {E : Type} [CommRing E] {β : S.A →+* E}
    (c' : ClearOver S.C S.c β) {χ : E →+* qbar} (δ : Sol χ (Sheet r c'))
    (base : M.q = χ.comp β)

/-- Use the nominated sheet on the translated cover to choose the lift. -/
def fromSheet : M.RoomLift U :=
  RoomEndpoint.liftThrough M U r (δ.toRingHom.comp (res r c'))
    (by rw [base]; exact over_res r c' δ)

/-- Lifting at the selected sheet leaves its values on room functions unchanged. -/
theorem fromSheet_res (x : r.E) :
    (fromSheet U M r c' δ base).facePoint c (res r c x) = δ (res r c' x) := by
  refine ((fromSheet U M r c' δ base).facePoint_res c x).trans ?_
  exact RoomEndpoint.constantCoeff_liftThrough M U r _ _ x

set_option maxHeartbeats 400000 in
/-- The face point is the prescribed sheet, under the same extension
of points that is used for all lifts of the translated cover. -/
theorem fromSheet_point :
    ∃ q : Sol M.q (Sheet r c) ≃ Sol χ (Sheet r c'),
      (∀ y x, q y (res r c' x) = y (res r c x)) ∧
      q ((fromSheet U M r c' δ base).facePoint c) = δ := by
  obtain ⟨q, hq⟩ : ∃ q : Sol M.q (Sheet r c) ≃ Sol χ (Sheet r c'),
      ∀ y x, q y (res r c' x) = y (res r c x) := by
    rw [base]
    exact extend_sheet r c c' β rfl χ
  refine ⟨q, hq, (solEquiv r c' χ).injective ?_⟩
  apply Sol.ext
  intro x
  refine (hq ((fromSheet U M r c' δ base).facePoint c) x).trans ?_
  exact fromSheet_res U M c r c' δ base x

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
