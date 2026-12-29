import SectionConjecture.LogBound.LegendreBlock.CMTateRow
import SectionConjecture.LogBound.PlaneAnchor.IntegralCusp
import SectionConjecture.LogBound.PlaneAnchor.RouteColor

/-!
# From the normalized cusp to arithmetic transports

The determinant of a good weight-one coefficient of rank two and the
cyclotomic character are trivial on geometric routes. They therefore
depend only on the projection to Spec ℚ, including when the endpoints
differ. Use the common multiplier chart to realize each such projection
by a face loop and compare with the determinant of its lift.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.LegendreBlock

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi.Route
open PlaneAnchor.Transport

section Determinant

variable {H : Hall} {V : Coeff H (Fin 2)}

private theorem geometric_det (good : V.Good) (weight : V.w = 1)
    (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (hr : color (base H) r = 1) :
    (V.tr s t r).val.det = 1 ∧ H.chi 2 r = 1 := by
  obtain ⟨p, rfl⟩ := (mem_range_sail H _).mpr hr
  clear hr
  induction p using Curves.ProPath.induction with
  | closed =>
    change IsClosed ({p : Curves.ProPath (H.loc s) (H.loc t) |
      (V.tr s t (sail H p)).val.det = 1} ∩ {p | H.chi 2 (sail H p) = 1})
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq ((Units.continuous_val.comp
        (V.continuous_tr s t)).matrix_det.comp (continuous_sail H)) continuous_const
    · exact isClosed_eq ((H.chi_cont 2).comp (continuous_sail H)) continuous_const
  | of p =>
    rw [sail_of]
    refine ⟨?_, H.chi_sail 2 p⟩
    have d : (V.toArithmeticSystem.betti s t p).val.det = 1 := by
      let z := H.covering.monodromy p ⟨s, rfl⟩
      exact shift_det_one good weight z.val t z.property
    rw [← V.toArithmeticSystem.map_betti s t p]
    change ((algebraMap ℚ ℚ_[2]).mapMatrix
      (V.toArithmeticSystem.betti s t p).val).det = 1
    rw [← RingHom.map_det, d, map_one]

/-- Both quantities can be read at any pair of endpoints with the same
arithmetic projection. -/
theorem det_of_same_color (good : V.Good) (weight : V.w = 1)
    (s t u v : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (q : H.Route (H.loc u) (H.loc v))
    (hc : color (base H) r = color (base H) q) :
    (V.tr s t r).val.det = (V.tr u v q).val.det ∧ H.chi 2 r = H.chi 2 q := by
  let p : Path.Homotopic.Quotient (H.loc s) (H.loc u) := .mk (PathConnectedSpace.somePath _ _)
  let a := H.sail p
  have ha : color (base H) a = 1 := color_arch (base H) H.seat p
  let b := (a.trans q).symm.trans r
  have hb : color (base H) b = 1 := by
    unfold b
    rw [color_trans, color_symm, color_trans, ha, mul_one, hc, mul_inv_cancel]
  obtain ⟨da, ca⟩ := geometric_det good weight s u a ha
  obtain ⟨db, cb⟩ := geometric_det good weight v t b hb
  have eq : r = (a.trans q).trans b := (Site.FPath.trans_symm_assoc (a.trans q) r).symm
  rw [eq, V.tr_trans s v t, V.tr_trans s u v, Units.val_mul, Units.val_mul, Matrix.det_mul,
    Matrix.det_mul, da, db, Hall.chi_trans, cb, Hall.chi_trans, ca]
  simp

end Determinant

/-- Realize the color at a specified point of a base over the smaller
field. The field automorphism may move this point, so append an
analytic path back to it. -/
theorem face_loop {D S : Hall} (x : D.Pt) (le : D.E ≤ S.E)
    {u v : S.Pt} (r : S.Route u v) :
    ∃ p : D.Route x x, color (base D) p = color (base S) r := by
  obtain ⟨σ, hσ⟩ := RouteColor.exists_path_eq (color (base S) r)
  let z : D.Pt := ⟨σ.toAlgHom.toRingHom.comp x.toRingHom, fun c =>
    (congrArg σ (x.commutes c)).trans
      (RouteColor.fixes_field S r σ hσ (IntermediateField.inclusion le c))⟩
  let p : Path.Homotopic.Quotient z x := .mk (PathConnectedSpace.somePath _ _)
  let a := D.via (x := x) (y := z) σ.toAlgHom.toRingHom (fun _ => rfl)
  have ha : color (base D) a = color (base S) r :=
    (RouteColor.color_via D (x := x) (z := z) σ (fun _ => rfl)).trans hσ
  have hp : color (base D) (D.sail p) = 1 := color_arch (base D) D.seat p
  exact ⟨a.trans (D.sail p), by rw [color_trans, hp, one_mul, ha]⟩

private theorem color_map {H J : Hall} (g : Hom H J) {x y : H.Pt} {s t : J.Pt}
    (a : g.pt x = s) (b : g.pt y = t) (p : H.Route x y) :
    color (base J) (g.send a b p) = color (base H) p :=
  color_send (base H) (base J) g.spec (g.seatOfEq a) (g.seatOfEq b) p

open Jacobi Tangent FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre PlaneAnchor.PlaneChart.Cubic
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

variable [Current] {D U S : Hall} {x : D.Pt}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {e : Edge D.A U.A} {f : Pass U (line E).H} {C : Coordinate e f}
    {V : Coeff (line E).H Ix}

/-- A determinant comparison on the lifts of a single unit-one ray
suffices on every route pulled back to a base over the face field. -/
theorem det_from_up (spec : LegendreFamily.Spec V) (a : MarkedRay U e x.toRingHom)
    (hc : e.base C.u = 1) (le : E ≤ D.E)
    (up : ∀ p : D.Route x x,
      (V.tr (f.lift (a.lift 1)) (f.lift (a.lift 1))
        (f.sendLift _ _ (a.up a p))).val.det = (((D.chi 2 p)⁻¹).val : ℚ_[2]))
    (ext : D.E ≤ S.E) (g : Pass S (line E).H) (s t : S.Mark)
    (r : S.Route (S.loc s) (S.loc t)) :
    algebraMap ℤ_[2] ℚ_[2] ((line E).H.chi 2 (g.sendLift s t r)).val *
      (V.tr (g.lift s) (g.lift t) (g.sendLift s t r)).val.det = 1 := by
  obtain ⟨M⟩ := CurveAnchor.Legendre.common E
  obtain ⟨m, j, hj, _, hs⟩ := over_one (x := x) C hc le a M
  obtain ⟨p, hp⟩ := face_loop (D := D) (S := S) x ext r
  let o := f.lift (a.lift 1)
  let q := f.sendLift (a.lift 1) (a.lift 1) (a.up a p)
  have cc : color (base (line E).H) (g.sendLift s t r) =
      color (base (line E).H) q := by
    have hq : j.send (hj _) (hj _) q = m.g.send rfl rfl p := hs p
    have h : color (base (line E).H) (g.sendLift s t r) = color (base S) r :=
      color_map g.toHom (g.loc_lift s).symm (g.loc_lift t).symm r
    rw [h, ← hp, ← color_map j (hj _) (hj _) q, hq, color_map]
  have cq : (line E).H.chi 2 q = D.chi 2 p := by
    have hq : j.send (hj _) (hj _) q = m.g.send rfl rfl p := hs p
    rw [← j.chi_send (p := 2) (hj _) (hj _) q, hq, Hom.chi_send]
  obtain ⟨d, c⟩ := det_of_same_color spec.good spec.weight
    (g.lift s) (g.lift t) o o (g.sendLift s t r) q cc
  have du : (V.tr o o q).val.det = (((D.chi 2 p)⁻¹).val : ℚ_[2]) := up p
  rw [d, c, du, cq, PadicInt.algebraMap_apply, ← PadicInt.coe_mul, Units.mul_inv,
    PadicInt.coe_one]

open Modularity.Pat

/-- For a normalized integral cusp, a rank-two intertwining equation
alone gives both CM transports on a route over the face field. -/
theorem cmPair_from_cusp (spec : LegendreFamily.Spec V)
    {P : Corrected e Ix x} (I : IntegralCusp P (spec.good.integral.pull f))
    (hc : e.base C.u = 1) (le : E ≤ D.E) (ext : D.E ≤ S.E)
    (g : Pass S (line E).H) (a : ℕ) (s t : S.Mark) (r : S.Route (S.loc s) (S.loc t))
    (J K : DP.Mat ℚ)
    (square : K.map (algebraMap ℚ ℚ_[2]) *
      (V.tr (g.lift s) (g.lift t) (g.sendLift s t r)).val =
      (V.tr (g.lift s) (g.lift t) (g.sendLift s t r)).val * J.map (algebraMap ℚ ℚ_[2])) :
    let W := (Coeff.plus^[a]) (V.sym (2*a))
    let T := W.toArithmeticSystem.pull g
    (T.tr s t r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmColumn a J) =
      algebraMap ℚ ℚ_[2] ∘ cmColumn a K ∧
    (T.dual.tr s t r).val *ᵥ (algebraMap ℚ ℚ_[2] ∘ cmRow a J) =
      algebraMap ℚ ℚ_[2] ∘ cmRow a K := by
  refine cmPair_tr spec a (g.lift s) (g.lift t) (g.sendLift s t r) J K square ?_
  refine det_from_up (C := C) (x := x) spec P.a hc le ?_ ext g s t r
  intro p
  have lift : (algebraMap ℤ_[2] ℚ_[2]).mapMatrix
      ((spec.good.integral.pull f).trZ _ _ (P.a.up P.a p)).val =
      (V.tr (f.lift P.mark) (f.lift P.mark) (f.sendLift _ _ (P.a.up P.a p))).val :=
    congrArg Units.val ((spec.good.integral.pull f).up_trZ _ _ (P.a.up P.a p))
  change (V.tr (f.lift P.mark) (f.lift P.mark) (f.sendLift _ _ (P.a.up P.a p))).val.det = _
  rw [← lift, ← RingHom.map_det]
  exact (congrArg (algebraMap ℤ_[2] ℚ_[2]) (I.det p)).trans (PadicInt.algebraMap_apply _)

end SectionConjecture.LogBound.LegendreBlock
end
