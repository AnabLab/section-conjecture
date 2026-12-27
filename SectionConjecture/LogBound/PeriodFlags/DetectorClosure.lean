import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction

/-!
# Detected panels in the ordinary diagram

Trperiod 1035–1157, Lemma 14.2 (addendum, Proposition 30).
Transport the test along the horizontal map on the given panel.
In particular the identity matrices in a panel view compare the
category operations with the actual direct sum and tensor panels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel PlaneAnchor

section
variable {H : Hall} {K : Type} [Field K] [CharZero K]
  {C : FlagCategory K} {φ : H.A →+* K} (v : PanelView C φ)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {P : Panel 2 H J}

private theorem detected_of_epi (hP : P.Sound) (X : C.FlagObject I)
    (pin : X.HasScalarAction) {p : Matrix J I K}
    (m : C.Map X.obj (v.obj P) p) (hor : Horizontal X.conn (P.matrix φ) p)
    (onto : Surjective p.mulVec) : v.Detected P := by
  letI : Algebra ℚ (LaurentSeries K) := DivisionRing.toRatAlgebra
  obtain ⟨F, lr, gr⟩ := X.playable
  let W : C.FlagObject J :=
    ⟨v.obj P, P.matrix φ, _, C.lr_map m onto lr, fun d => (gr d).map (hor.covL_mulVec d)⟩
  have arrow : X.Hom W p := ⟨m, hor⟩
  exact ⟨hP, W, rfl, rfl, pin.of_epi arrow onto⟩

private theorem detected_of_mono (hP : P.Sound) (X : C.FlagObject I)
    (pin : X.HasScalarAction) {p : Matrix I J K}
    (m : C.Map (v.obj P) X.obj p) (hor : Horizontal (P.matrix φ) X.conn p)
    (inj : Injective p.mulVec) : v.Detected P := by
  letI : Algebra ℚ (LaurentSeries K) := DivisionRing.toRatAlgebra
  obtain ⟨F, lr, gr⟩ := X.playable
  let W : C.FlagObject J :=
    ⟨v.obj P, P.matrix φ, _, C.lr_comap m inj lr, fun d => (gr d).comap (hor.covL_mulVec d)⟩
  have arrow : W.Hom X p := ⟨m, hor⟩
  exact ⟨hP, W, rfl, rfl, pin.of_mono arrow inj⟩

private theorem detected_of_identity (hP : P.Sound) (X : C.FlagObject J)
    (pin : X.HasScalarAction) (m : C.Map X.obj (v.obj P) 1)
    (e : X.conn = P.matrix φ) : v.Detected P := by
  refine detected_of_epi v hP X pin m ?_ Groups.msurj_one
  rw [e]
  exact horizontal_one _
end

/-- Propagate the playable test and the scalar action along the same
panel morphism at each step of the construction (trperiod 1129–1155). -/
theorem detectorClosure_of_panelView {H : Hall} {K : Type} [Field K] [CharZero K]
    {C : FlagCategory K} {φ : H.A →+* K} (v : PanelView C φ) :
    DetectorClosure v := by
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let : Clarity := Clarity.holds
  let : HorizontalClosure := HorizontalClosure.of_prerequisites
  intro I J _ _ _ _ h Y Z P curve coord built
  induction built with
  | curve => exact curve
  | coordinate j => exact coord j
  | unit =>
    refine detected_of_identity v (Panel.Sound.powers 2 H Unit 0) C.one C.pinned_one v.unit ?_
    funext δ
    exact (Panel.powers_matrix (p := 2) (n := Unit) 0 φ δ).symm
  | sum _ _ ih ik =>
    obtain ⟨hp, X, ex, cx, px⟩ := ih
    obtain ⟨hq, W, ew, cw, pw⟩ := ik
    refine detected_of_identity v (hp.sum hq) (X.plus W) (px.plus pw) ?_ ?_
    · change C.Map (C.sum X.obj W.obj) _ _
      rw [ex, ew]
      exact v.sum _ _
    · change cPlus X.conn W.conn = _
      rw [cx, cw]
      exact funext fun δ => (Panel.sum_matrix hp hq φ δ).symm
  | tensor _ _ ih ik =>
    obtain ⟨hp, X, ex, cx, px⟩ := ih
    obtain ⟨hq, W, ew, cw, pw⟩ := ik
    refine detected_of_identity v (hp.tensor hq) (X.tensor W) (px.tensor pw) ?_ ?_
    · change C.Map (C.tensor X.obj W.obj) _ _
      rw [ex, ew]
      exact v.tensor _ _
    · change cTensor X.conn W.conn = _
      rw [cx, cw]
      funext δ
      rw [cTensor, OAI.AlgebraicGeometry.ZilberPink.Period.cross_eq, Panel.tensor_matrix hp hq]
  | sub f mono _ ih =>
    obtain ⟨hq, X, ex, cx, px⟩ := ih
    have hp := Panel.Sound.mono f mono hq
    refine detected_of_mono v hp X px (p := f.dR.map φ) ?_ ?_ ((f.dR_inj φ).mp mono)
    · rw [ex]
      exact v.arrow f
    · rw [cx]
      exact f.commutes hp hq φ
  | quot f epi _ ih =>
    obtain ⟨hp, X, ex, cx, px⟩ := ih
    have hq := Panel.Sound.epi f epi hp
    refine detected_of_epi v hq X px (p := f.dR.map φ) ?_ ?_ ((f.dR_surj φ).mp epi)
    · rw [ex]
      exact v.arrow f
    · rw [cx]
      exact f.commutes hp hq φ

end
end SectionConjecture.LogBound.PeriodFlags
