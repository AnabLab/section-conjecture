import SectionConjecture.LogBound.CurveAnchor.Interpolate

/-!
# The actual Legendre transports in the corrected markings

A continuous logarithm along a face path makes transport the
identity in the corresponding two sector markings. Tangential
inertia gives the inverse positive shift in those same markings.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre.Coordinate

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily
open Matrix Filter
open scoped unitInterval Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t : D.Pt}
    (C : Coordinate e f) (a : MarkedRay U e s.toRingHom) (b : MarkedRay U e t.toRingHom)
    {V : Panel 2 (line E).H Ix} (F : Frame V)

private lemma start {w : ℂ} (h : Complex.exp w = s (e.base C.u)) :
    C.value a 0 = Complex.exp w := (C.value_zero a).trans h.symm

private lemma Z_cut (c : ℂ) (r : I) (hr : 0 < r) :
    C.Z (cut a r hr) c 1 = C.Z a c r := by
  simp [Z, rayLog, cut, value]

variable [Current]

private theorem shortened (p : Path s t) (c : I → ℂ) (hc : Continuous c)
    (hp : ∀ i, Complex.exp (c i) = p i (e.base C.u)) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ z : I → (line E).H.Mark,
      z 0 = F.A.mark (C.Z a (c 0) r) ∧ z 1 = F.A.mark (C.Z b (c 1) r) ∧
      Follows (line E).H
        (f.sendLift _ _ ((cut a r hr).up (cut b r hr) (D.sail ⟦p⟧))) z := by
  have h0 := C.start a (w := c 0) (by rw [hp, p.source])
  have h1 := C.start b (w := c 1) (by rw [hp, p.target])
  have h := all_short (high_blend (C.high_Z a _ h0) (C.high_Z b _ h1)
    (F.A.cont.and F.coord_eq))
  filter_upwards [C.short a _ h0, C.short b _ h1, h] with r ha hb hs hr
  refine ⟨fun i => F.A.mark (C.segment (cut a r hr) (cut b r hr) c 1 i), ?_, ?_,
    C.follow_segment _ _ c p hc hp (ha hr) (hb hr) F (fun j hj => hs j hj)⟩
  · simp [segment, Z_cut]
  simp [segment, Z_cut]

local notation "ι" => GeneralLinearGroup.map (n := Ix) (algebraMap ℚ ℚ_[2])

/-- On the analytic leg, take the two changes from the ray comparison,
using a single continuation of the logarithm of the multiplier. -/
theorem analytic (p : Path s t) (c : I → ℂ) (hc : Continuous c)
    (hp : ∀ i, Complex.exp (c i) = p i (e.base C.u)) {A B : GL Ix ℚ}
    (ha : F.A.Changes a f (C.value a) (c 0) A)
    (hb : F.A.Changes b f (C.value b) (c 1) B) :
    ι B * (V.toArithmeticSystem.pull f).tr _ _ (a.up b (D.sail ⟦p⟧)) = ι A :=
  tr_of_short a b f V.toArithmeticSystem _ ha hb (C.shortened a b F p c hc hp)

/-- Inertia is the inverse shift in the sector marking on any ray.
Here T is specified by the same frame as the limit on Hom columns. -/
theorem inertia {c : ℂ} (hc : Complex.exp c = s (e.base C.u)) {A : GL Ix ℚ}
    (ha : F.A.Changes a f (C.value a) c A) :
    ι A * (V.toArithmeticSystem.pull f).tr _ _ a.inertia = ι F.T⁻¹ * ι A := by
  have ht : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
      V.shift (F.A.mark (C.Z a c i)) (F.A.mark (C.Z (turned a) c i)) d = F.T := by
    filter_upwards [(C.high_Z a c (C.start a hc)).eventually F.shift] with i hi
    have h : C.Z (turned a) c i = C.Z a c i + 1 := by
      simp [Z, rayLog, turned, Ray.turn, value, add_right_comm]
    rw [h]
    exact hi
  have h := C.shortened a (turned a) F (.refl s) (fun _ => c) continuous_const (fun _ => hc)
  erw [D.sail_refl] at h
  exact inertia_of_short a f V.toArithmeticSystem ha ht h

end SectionConjecture.LogBound.CurveAnchor.Legendre.Coordinate
