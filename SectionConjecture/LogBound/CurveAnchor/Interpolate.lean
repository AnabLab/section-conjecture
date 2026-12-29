import SectionConjecture.LogBound.CurveAnchor.Segment
import SectionConjecture.LogBound.CurveAnchor.Tail

/-!
# Legendre interpolation over a face path

Interpolate the two Legendre logarithms in an upper half-plane.
For the logarithm of the unit, start with the prescribed continuation
on the face and add the interpolation of the deviations from its two
endpoint values. Subtraction recovers the original parameter logarithms
on the two rays exactly.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre.Coordinate

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily
open Filter Set
open scoped unitInterval Topology

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s t : D.Pt}
    (C : Coordinate e f) (a : MarkedRay U e s.toRingHom) (b : MarkedRay U e t.toRingHom)
    (c : I → ℂ)

private def correction (i j : I) : ℂ :=
  blend i (offset (c 0) (C.value a j)) (offset (c 1) (C.value b j)) +
    (c i / τ - blend i (c 0 / τ) (c 1 / τ))

private lemma correction_cont (hc : Continuous c)
    (ha : C.Short a (c 0)) (hb : C.Short b (c 1)) :
    Continuous (fun v : I × I => C.correction a b c v.1 v.2) :=
  (continuous_blend.comp (continuous_fst.prodMk
    ((ha.corr.comp continuous_snd).prodMk (hb.corr.comp continuous_snd)))).add
    (((hc.comp continuous_fst).div_const _).sub
      (continuous_blend.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_const))))

private lemma at_face (ha : C.Short a (c 0)) (hb : C.Short b (c 1)) (i : I) :
    Puiseux.q (C.correction a b c i 0) = Complex.exp (c i) := by
  rw [correction, ha.start, hb.start, offset_at, offset_at, add_sub_cancel,
    ← offset_at, q_offset _ (Complex.exp_ne_zero _)]

/-- The path in the logarithm plane at ray time j. -/
def segment (j i : I) : ℂ := blend i (C.Z a (c 0) j) (C.Z b (c 1) j)

private lemma blend_cont {g h : I → ℂ}
    (hg : ContinuousOn g (Ioi 0)) (hh : ContinuousOn h (Ioi 0)) :
    ContinuousOn (fun v : I × I => blend v.1 (g v.2) (h v.2)) {v | 0 < v.2} := by
  have h₁ : Continuous (fun v : I × I => (v.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : ContinuousOn (fun v : I × I => g v.2) {v | 0 < v.2} :=
    hg.comp continuous_snd.continuousOn (fun _ hv => hv)
  have h₃ : ContinuousOn (fun v : I × I => h v.2) {v | 0 < v.2} :=
    hh.comp continuous_snd.continuousOn (fun _ hv => hv)
  unfold blend
  exact ((continuous_const.sub h₁).continuousOn.smul h₂).add (h₁.continuousOn.smul h₃)

private lemma segment_cont (ha : C.Short a (c 0)) (hb : C.Short b (c 1)) :
    ContinuousOn (fun v : I × I => C.segment a b c v.2 v.1) {v | 0 < v.2} :=
  blend_cont ha.cont hb.cont

variable (p : Path s t) (hc : Continuous c) (hp : ∀ i, Complex.exp (c i) = p i (e.base C.u))
    (ha : C.Short a (c 0)) (hb : C.Short b (c 1))
    {V : Panel 2 (line E).H Ix} (F : Frame V)
    (hs : ∀ j : I, 0 < j → ∀ i : I, ContinuousAt F.A.mark (C.segment a b c j i) ∧
      coord (F.A.mark (C.segment a b c j i)) = Puiseux.q (C.segment a b c j i))

private def motion (hc : Continuous c) (hp : ∀ i, Complex.exp (c i) = p i (e.base C.u))
    (ha : C.Short a (c 0)) (hb : C.Short b (c 1)) (F : Frame V)
    (hs : ∀ j : I, 0 < j → ∀ i : I, ContinuousAt F.A.mark (C.segment a b c j i) ∧
      coord (F.A.mark (C.segment a b c j i)) = Puiseux.q (C.segment a b c j i)) :
    Motion C p where
  X := diskSegment (C.Z a (c 0)) (C.Z b (c 1))
  u i j := Puiseux.q (C.correction a b c i j)
  z i j := C.segment a b c j i - C.correction a b c i j
  unit _ _ := Puiseux.q_ne _
  good i j := by
    rcases eq_or_lt_of_le (show (0 : I) ≤ j from bot_le) with h | h
    · simp [← h, diskSegment]
    simpa [diskSegment, h.ne', segment] using
      (show (Puiseux.q (C.segment a b c j i))^2 ≠ 1 by
        rw [← (hs j h i).2]
        exact (LegendreFamily.good _).2)
  zero _ := by simp [diskSegment]
  face i := (C.at_face a b c ha hb i).trans (hp i)
  contX := diskSegment_cont (C.high_Z _ _ ha.start) (C.high_Z _ _ hb.start) ha.cont hb.cont
  contU := Puiseux.continuous_q.comp (C.correction_cont a b c hc ha hb)
  arg := (C.segment_cont a b c ha hb).sub (C.correction_cont a b c hc ha hb).continuousOn
  exp i j hj := by
    rw [← Puiseux.q_add, sub_add_cancel]
    simp [diskSegment, hj.ne', segment]

include hc hp ha hb hs in
/-- If both rays and the segment are in the prescribed charts, the
Legendre marking along the final segment follows the tangential route. -/
theorem follow_segment [Current] :
    Follows (line E).H (f.sendLift _ _ (a.up b (D.sail ⟦p⟧)))
      (fun i => F.A.mark (C.segment a b c 1 i)) := by
  let M := C.motion a b c p hc hp ha hb F hs
  apply M.follows a b
  · constructor
    · intro j
      change Puiseux.q (C.correction a b c 0 j) = _
      simpa [correction, value] using q_offset _ (C.value_ne a j)
    intro j
    change C.segment a b c j 0 - C.correction a b c 0 j = _
    simp [segment, correction, Z, rayLog]
  · constructor
    · intro j
      change Puiseux.q (C.correction a b c 1 j) = _
      simpa [correction, value] using q_offset _ (C.value_ne b j)
    intro j
    change C.segment a b c j 1 - C.correction a b c 1 j = _
    simp [segment, correction, Z, rayLog]
  · have h : Continuous (C.segment a b c 1) :=
      continuous_blend.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    exact continuous_iff_continuousAt.mpr fun i => (hs 1 zero_lt_one i).1.comp h.continuousAt
  intro i
  simpa [M, motion, diskSegment, segment] using (hs 1 zero_lt_one i).2

end SectionConjecture.LogBound.CurveAnchor.Legendre.Coordinate
