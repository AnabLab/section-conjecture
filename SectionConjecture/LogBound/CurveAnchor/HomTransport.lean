import SectionConjecture.LogBound.CurveAnchor.HomBasis
import SectionConjecture.LogBound.CurveAnchor.Paired

/-!
# The trace quotient intertwines the two-factor arithmetic transport

Apply the relative matrix identities to the changed Hom basis and use
the trace-pair calculation with the actual dyadic Kummer shift.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix PeriodLemmas.Kummer KummerPanel
open scoped unitInterval

attribute [local instance] etaleAnFacts PeriodSystems.TateCharacter.Theory.holds

variable {R : Type} [CommRing R]

private theorem change_basis (A B C D U V : GL Ix R) (X : Square R) :
    (D * V * B⁻¹).val * (B.val * X * A⁻¹.val) * (C * U * A⁻¹)⁻¹.val =
    D.val * (V.val * X * U⁻¹.val) * C⁻¹.val := by
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc B⁻¹.val B.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc A⁻¹.val A.val]

/-- The corrected pair identities expressed as an equality on the entire
Hom basis. The target has the inverse-transpose Kummer action. -/
theorem projection_transport (N : Square R) (hn : N * N = 0)
    (χ : Rˣ) (k : R) (A B C D U V : GL Ix R)
    (h : (C * U * A⁻¹).val * N = (χ : R) • (N * (C * U * A⁻¹).val))
    (g : (D * V * B⁻¹).val = (1 - k • N) * (C * U * A⁻¹).val) :
    (lowerUnit χ⁻¹ (-((χ⁻¹ : Rˣ) : R) * k)).val * projection N A B =
      projection N C D * (action U V).val := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨X,rfl⟩ := flat_surj v
  rw [← mulVec_mulVec, ← mulVec_mulVec, projection_apply, action_apply, projection_apply,
    ← quotient_change hn h g, change_basis]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {H J : Hall} {e : Edge H.A J.A} {f g : Pass J (line E).H} {s t : H.Pt}
    {V : Panel 2 (line E).H Ix}

local notation "ι" => algebraMap ℚ ℚ_[2]

/-- The arithmetic field on arbitrary marked rays in the tensor basis.
Here y is the face ratio, and a,b are the logarithms of y prescribed
at the two ends by the target panel. -/
theorem arithmetic [Current] (le : E ≤ H.E) (F : Frame V)
    (C : Coordinate e f) (C' : Coordinate e g)
    (y : H.Aˣ) (hu : e.base C'.u = e.base C.u * y)
    (p : MarkedRay J e s.toRingHom) (q : MarkedRay J e t.toRingHom)
    {c d a b : ℂ} (hc : Complex.exp c = s (e.base C.u)) (hd : Complex.exp d = t (e.base C.u))
    (ha : Complex.exp a = s y) (hb : Complex.exp b = t y)
    {A B A' B' : GL Ix ℚ}
    (hA : F.A.Changes p f (C.value p) c A)
    (hB : F.A.Changes q f (C.value q) d B)
    (hA' : F.A.Changes p g (C'.value p) (c + a) A')
    (hB' : F.A.Changes q g (C'.value q) (d + b) B') (r : H.Route s t) :
    let χ : ℚ_[2] := (((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
    !![χ, 0; -χ * (shift 2 y a b r : ℚ_[2]), 1] * (projection F.N A A').map ι =
      (projection F.N B B').map ι * (action
        ((V.toArithmeticSystem.pull f).tr _ _ (p.up q r))
        ((V.toArithmeticSystem.pull g).tr _ _ (p.up q r))).val := by
  obtain ⟨h,k⟩ := paired_changes le F C C' y hu p q hc hd ha hb hA hB hA' hB' r
  rw [Hall.chi, dite_eq_left PeriodSystems.TateCharacter.Theory.holds] at h
  let χ := Units.map (algebraMap ℤ_[2] ℚ_[2]).toMonoidHom (scale 2 r)
  have eq := projection_transport _ F.square_N₂ χ _ _ _ _ _ _ _ h k
  dsimp only
  rw [map_projection, map_projection]
  exact eq

end SectionConjecture.LogBound.CurveAnchor.Legendre
