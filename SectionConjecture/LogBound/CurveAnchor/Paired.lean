import SectionConjecture.LogBound.CurveAnchor.Project
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Evaluation

/-!
# Arithmetic transport for two supplied Legendre factors

No lift of either map has to be changed in the statement. The
auxiliary projection is eliminated using the comparison shifts.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix PeriodLemmas.Kummer

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f g : Pass U (line E).H} {s t : D.Pt}
    {V : Panel 2 (line E).H Ix} {F : Frame V} {C : Coordinate e f} {C' : Coordinate e g}

lemma Coordinate.face_algebra (C : Coordinate e f) (le : E ≤ D.E) (r : E) :
    e.base (C.c r) = Plain.fieldHom D le r := by
  apply hall_ext
  intro x
  rw [C.face]
  exact (x.commutes (IntermediateField.inclusion le r)).symm

/-- Identify the input to the comparison theorem when the coordinate
was constructed from the equation with denominators cleared. -/
lemma Coordinate.value_fraction (C : Coordinate e f) {k v : e.A}
    (hv : IsUnit v) (h : C.u * v = k) (p : MarkedRay U e s.toRingHom) :
    C.value p = factor p k v :=
  funext (C.eval_fraction p hv h)

lemma Coordinate.unit_face (C : Coordinate e f) {k v : e.A}
    (hv : e.base v = 1) (h : C.u * v = k) : e.base C.u = e.base k := by
  rw [← h, map_mul, hv, mul_one]

variable [Current]

/-- The two corrected transports on an arbitrary edge with multiplier
ratio y. Only their face logarithms enter the Kummer shift. -/
theorem paired (le : E ≤ D.E) (P : Endpoint C F s) (Q : Endpoint C F t)
    (P' : Endpoint C' F s) (Q' : Endpoint C' F t)
    (y : D.Aˣ) (hu : e.base C'.u = e.base C.u * y)
    (a b : ℂ) (ha : Complex.exp a = s y) (hb : Complex.exp b = t y)
    (hP : P'.log = P.log + a) (hQ : Q'.log = Q.log + b) (r : D.Route s t) :
    (P.tr Q r).val * F.N₂ = ((D.chi 2 r).val : ℚ_[2]) • (F.N₂ * (P.tr Q r).val) ∧
    (P'.tr Q' r).val = (1 - (shift 2 y a b r : ℚ_[2]) • F.N₂) * (P.tr Q r).val := by
  obtain ⟨M⟩ := common E
  obtain ⟨m⟩ := C.map_exists le (C.face_algebra le) M
  obtain ⟨n⟩ := C'.map_exists le (C'.face_algebra le) M
  have h : n.g.ψ M.coord.unitD = m.g.ψ M.coord.unitD * y := by
    rw [m.unitD, n.unitD]
    exact hu
  have k := Endpoint.relative_unit (n.project P') (n.project Q') (m.project P) (m.project Q)
    n.g m.g rfl rfl rfl rfl y h a b ha hb hP hQ r
  rw [n.tr, m.tr] at k
  exact ⟨P.cyclo Q r, k⟩

local notation "ι" => GeneralLinearGroup.map (n := Ix) (algebraMap ℚ ℚ_[2])

/-- Version with the two passes, the shared marked rays, and the
four rational comparison changes as in the Hom limit. -/
theorem paired_changes (le : E ≤ D.E) (F : Frame V) (C : Coordinate e f) (C' : Coordinate e g)
    (y : D.Aˣ) (hu : e.base C'.u = e.base C.u * y)
    (p : MarkedRay U e s.toRingHom) (q : MarkedRay U e t.toRingHom)
    {c d a b : ℂ} (hc : Complex.exp c = s (e.base C.u)) (hd : Complex.exp d = t (e.base C.u))
    (ha : Complex.exp a = s y) (hb : Complex.exp b = t y)
    {A B A' B' : GL Ix ℚ}
    (hA : F.A.Changes p f (C.value p) c A)
    (hB : F.A.Changes q f (C.value q) d B)
    (hA' : F.A.Changes p g (C'.value p) (c + a) A')
    (hB' : F.A.Changes q g (C'.value q) (d + b) B') (r : D.Route s t) :
    let R := ι B * (V.toArithmeticSystem.pull f).tr _ _ (p.up q r) * (ι A)⁻¹
    let S := ι B' * (V.toArithmeticSystem.pull g).tr _ _ (p.up q r) * (ι A')⁻¹
    R.val * F.N₂ = ((D.chi 2 r).val : ℚ_[2]) • (F.N₂ * R.val) ∧
    S.val = (1 - (shift 2 y a b r : ℚ_[2]) • F.N₂) * R.val := by
  have h : Complex.exp (c + a) = s (e.base C'.u) := by
    rw [Complex.exp_add, hc, ha, hu, map_mul]
  have k : Complex.exp (d + b) = t (e.base C'.u) := by
    rw [Complex.exp_add, hd, hb, hu, map_mul]
  exact paired (F := F) (C := C) (C' := C') le
    ⟨⟨p, A⟩, c, hc, hA⟩ ⟨⟨q, B⟩, d, hd, hB⟩ ⟨⟨p, A'⟩, c + a, h, hA'⟩
    ⟨⟨q, B'⟩, d + b, k, hB'⟩ y hu a b ha hb rfl rfl r

end SectionConjecture.LogBound.CurveAnchor.Legendre
