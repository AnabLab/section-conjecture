import SectionConjecture.LogBound.CurveAnchor.CommonChart
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# Change of the comparison basis under projection to the common chart

The marking of the composite need not be the marking we started
with. Their fixed rational difference enters the comparison shift
and cancels out of the corrected transport.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre.Common.Map

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix
open scoped unitInterval Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t : D.Pt}
    {V : Panel 2 (line E).H Ix} {F : Frame V} {C : Coordinate e f}
    {M : Common E} (m : M.Map C)

/-- The pulled-back face unit. -/
lemma unitD : m.g.ψ M.coord.unitD = C.unitD := by
  change m.g.ψ ((chart E).edge.base M.coord.u) = e.base C.u
  have h := RingHom.congr_fun m.square.q.onFace M.coord.u
  rw [RingHom.comp_apply, m.square.face, RingHom.comp_apply, m.unit] at h
  exact h

lemma value (a : MarkedRay U e s.toRingHom) :
    M.coord.value (m.square.push a) = C.value a := by
  funext i
  change a.ray.point i (m.square.q.ambient M.coord.u) = a.ray.point i C.u
  rw [m.unit]

/-- Change of marking from the composite pass to the original pass. -/
def change (V : Panel 2 (line E).H Ix) : GL Ix ℚ :=
  V.slipped (M.π.comp m.p) f m.comp

variable (P : Endpoint C F s) (Q : Endpoint C F t)

/-- Project the ray and correct the marking by the one fixed matrix. -/
def project : Endpoint M.coord F (m.g.pt s) where
  a := m.square.push P.a
  B := P.B * m.change V
  log := P.log
  exp := by
    change Complex.exp P.log = s (m.g.ψ M.coord.unitD)
    rw [m.unitD]
    exact P.exp
  changes := by
    rw [m.value]
    filter_upwards [P.changes] with i hi
    obtain ⟨d,hd⟩ := hi
    let b := (M.π.comp m.p).loc_slip f m.comp (P.a.lift i)
    refine ⟨b.trans d, ?_⟩
    have h := V.shift_trans _ _ _ b d
    rw [hd, ← V.slipped_eq (M.π.comp m.p) f m.comp (P.a.lift i)] at h
    exact h

variable [Current]

local notation "ι" => GeneralLinearGroup.map (n := Ix) (algebraMap ℚ ℚ_[2])

private lemma open_tr (r : D.Route s t) :
    (V.toArithmeticSystem.pull M.π).tr _ _
      ((m.project P).a.up (m.project Q).a (m.g.send rfl rfl r)) =
    (V.toArithmeticSystem.pull (M.π.comp m.p)).tr _ _ (P.a.up Q.a r) := by
  rw [ArithmeticSystem.pull_tr, ArithmeticSystem.pull_tr, Pass.comp_sendLift,
    m.square.up P.a Q.a r]
  rfl

omit [Current] in
private lemma absorb {A B S L R : GL Ix ℚ_[2]} (h : R * S = S * L) :
    B * S * L * (A * S)⁻¹ = B * R * A⁻¹ := by
  rw [_root_.mul_inv_rev, mul_assoc B S, ← h, ← mul_assoc B R, mul_assoc,
    ← mul_assoc S, mul_inv_cancel, one_mul]

/-- On the whole arithmetic route space, with arbitrary choices
of the two passes, corrected transport is preserved by projection. -/
theorem tr (r : D.Route s t) :
    (m.project P).tr (m.project Q) (m.g.send rfl rfl r) = P.tr Q r := by
  unfold Endpoint.tr Corrected.tr Corrected.along
  erw [m.open_tr P Q r]
  change ι (Q.B * m.change V) * _ * (ι (P.B * m.change V))⁻¹ = _
  rw [map_mul, map_mul]
  exact absorb (V.slipped_tr (M.π.comp m.p) f m.comp _ _ (P.a.up Q.a r))

end SectionConjecture.LogBound.CurveAnchor.Legendre.Common.Map
