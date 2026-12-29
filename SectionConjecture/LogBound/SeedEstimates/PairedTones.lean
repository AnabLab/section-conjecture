import SectionConjecture.LogBound.SeedEstimates.PairedBells
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart

/-!
Hodge classes in the paired detector over its auxiliary section.
Use any adapted de Rham frame at the common point of the two arms.
Its choice cancels from the integral generator and the covector.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open SectionConjecture.LogBound.LegendreBlock
open FormalFlags FlagInterpolation

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H : Hall}
    {a : Marking P H} {V : PeriodVariation B n} {f g : Pass H B.U}
    (D : Diagonal a V f g)

private def unitVec (i : n × n) : ℂ := (1 : Matrix n n ℂ) i.1 i.2

/-- The common adapted frame cancels, even at different markings. -/
private theorem frames (x : P.Y) (hx : x ∈ P.landing) :
    ∃ (U W : GL n ℂ) (d : n → ℤ),
      V.F (f.lift (a.mark x)) = framed U.val d ∧
      V.F (g.lift (a.mark x)) = framed W.val d ∧
      GeneralLinearGroup.map (algebraMap ℤ ℂ) (D.sectionZ x hx) = U * W⁻¹ := by
  let p := f.lift (a.mark x)
  let q := g.lift (a.mark x)
  have same : B.U.loc q = B.U.loc p := D.same x hx
  obtain ⟨A, d, adapts, unit⟩ := D.good.cover (B.loc.pt (B.U.loc p))
  refine ⟨V.P p * unit.unit, V.P q * unit.unit, d, ?_, ?_, ?_⟩
  · change push _ (V.Fd (B.loc.pt (B.U.loc p))) =
      push ((V.P p).val * unit.unit.val) (std d)
    rw [adapts _ unit, push_mul, unit.unit_spec]
  · change push _ (V.Fd (B.loc.pt (B.U.loc q))) =
      push ((V.P q).val * unit.unit.val) (std d)
    rw [same, adapts _ unit, push_mul, unit.unit_spec]
  · unfold sectionZ
    rw [D.shiftC, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

/-- The cold class has filtration degree at least zero and the hot
class annihilates filtration degree at least one. -/
theorem tones [Nonempty n] (full : ∀ x ∈ P.landing, a.Full (system V f g) x)
    (x : P.Y) (hx : x ∈ P.landing) (hot : Bool)
    (i : ((D.marked full).bell hot).Name) :
    Tone hot
      (ModuleFlag.tensor (V.F (f.lift (a.mark x))) (dualF (V.F (g.lift (a.mark x)))))
      (fun j => (((D.marked full).bell hot).note i x j : ℂ)) := by
  obtain ⟨U, W, d, hU, hW, mat⟩ := D.frames x hx
  rw [hU, hW, dual_framed, tensor_framed]
  let Y := glTens (U, glDual W)
  let e := fun i : n × n => d i.1 + -d i.2
  cases hot
  · have cold : (fun j => (D.note false x hx j : ℂ)) = Y.val *ᵥ unitVec := by
      change (fun i : n × n => (GeneralLinearGroup.map (algebraMap ℤ ℂ)
        (D.sectionZ x hx)).val i.1 i.2) = Y.val *ᵥ unitVec
      rw [mat]
      unfold unitVec
      simpa only [mul_one, Units.val_one, Y] using (acting U W 1).symm
    change (fun j => ((D.bell false).note () x j : ℂ)) ∈ framed Y.val e 0
    rw [D.bell_note false x hx, cold]
    refine ⟨unitVec, ?_, rfl⟩
    rintro ⟨j,k⟩ h
    change d j + -d k < 0 at h
    exact Matrix.one_apply_ne (show j ≠ k by rintro rfl; omega)
  · have trace : (fun j => (D.note true x hx j : ℂ)) = (glDual Y).val *ᵥ unitVec := by
      change (fun i : n × n => (GeneralLinearGroup.map (algebraMap ℤ ℂ)
        (glDual (D.sectionZ x hx))).val i.1 i.2) =
          (glTens (glDual U,glDual (glDual W))).val *ᵥ unitVec
      rw [map_glDual, mat, map_mul, map_inv]
      unfold unitVec
      simpa only [mul_one, Units.val_one] using (acting (glDual U) (glDual W) 1).symm
    change ∀ y ∈ framed Y.val e 1, (fun j => ((D.bell true).note () x j : ℂ)) ⬝ᵥ y = 0
    rw [D.bell_note true x hx, trace]
    rintro _ ⟨v, hv, rfl⟩
    rw [Matrix.mulVecLin_apply, dotProduct_glDual_mulVec]
    apply Finset.sum_eq_zero
    rintro ⟨j,k⟩ _
    by_cases h : j = k
    · subst k
      have zero : v (j,j) = 0 := hv (j,j) (by change d j + -d j < 1; omega)
      rw [zero, mul_zero]
    · rw [show unitVec (j,k) = 0 from Matrix.one_apply_ne h, zero_mul]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.Diagonal
