import SectionConjecture.LogBound.LegendreBlock.Marked
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart

/-!
# Identity and trace at the end of a marked loop

At the landing the two Legendre parameters agree. The two period
matrices differ by the change of marking. Thus the identity in de Rham
coordinates gives the cold generator in the original marking. Its dual
annihilates filtration degree one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Lines

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Groups Matrix

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {a : Pair c}
    (l : Lines P a) (aux : ∀ t, P.aux t = 1)

/-- Matrix entries of the identity in the original de Rham frame. -/
def oneVec (i : Ix × Ix) : ℂ := (1 : Square ℂ) i.1 i.2

theorem note_cold (x : P.Y) (hx : x ∈ P.landing) :
    (fun i => (l.note aux false x hx i : ℂ)) =
      (a.variation.P (l.mark x)).val *ᵥ oneVec := by
  let s := l.mark x
  let U := a.model.L.P (a.x₂.lift s)
  let V := a.model.L.P (a.x₁.lift s)
  change (fun i => (GeneralLinearGroup.map (algebraMap ℤ ℂ)
    (l.sectionZ aux x hx)).val i.1 i.2) = (glTens (U,glDual V)).val *ᵥ oneVec
  unfold sectionZ oneVec
  rw [changeC]
  simpa only [mul_one, Units.val_one, U, V, s] using (acting U V 1).symm

theorem note_hot (x : P.Y) (hx : x ∈ P.landing) :
    (fun i => (l.note aux true x hx i : ℂ)) =
      (glDual (a.variation.P (l.mark x))).val *ᵥ oneVec := by
  let s := l.mark x
  let U := a.model.L.P (a.x₂.lift s)
  let V := a.model.L.P (a.x₁.lift s)
  change (fun i => (GeneralLinearGroup.map (algebraMap ℤ ℂ)
    (glDual (l.sectionZ aux x hx))).val i.1 i.2) =
    (glTens (glDual U,glDual (glDual V))).val *ᵥ oneVec
  unfold sectionZ oneVec
  rw [map_glDual, changeC, map_mul, map_inv]
  simpa only [mul_one, Units.val_one, U, V, s] using (acting (glDual U) (glDual V) 1).symm

theorem tones (x : P.Y) (hx : x ∈ P.landing) (hot : Bool)
    (i : ((l.marked aux).bell hot).Name) :
    Tone hot (a.variation.F (l.mark x))
      (fun j => (((l.marked aux).bell hot).note i x j : ℂ)) := by
  cases hot
  · change (fun j => ((l.bell aux false).note () x j : ℂ)) ∈ a.variation.F (l.mark x) 0
    rw [l.bell_note aux false x hx, l.note_cold]
    refine ⟨oneVec, ?_, rfl⟩
    rintro ⟨j,k⟩ h
    change a.model.L.grade j + -a.model.L.grade k < 0 at h
    have ne : j ≠ k := by rintro rfl; omega
    exact Matrix.one_apply_ne ne
  · change ∀ y ∈ a.variation.F (l.mark x) 1, (fun j =>
      ((l.bell aux true).note () x j : ℂ)) ⬝ᵥ y = 0
    rw [l.bell_note aux true x hx, l.note_hot]
    rintro _ ⟨v, hv, rfl⟩
    rw [Matrix.mulVecLin_apply, dotProduct_glDual_mulVec]
    apply Finset.sum_eq_zero
    rintro ⟨j,k⟩ _
    by_cases h : j = k
    · subst k
      have e : v (j,j) = 0 := hv (j,j) (by
        change a.model.L.grade j + -a.model.L.grade j < 1
        omega)
      rw [e, mul_zero]
    · rw [show oneVec (j,k) = 0 from Matrix.one_apply_ne h, zero_mul]

end
end SectionConjecture.LogBound.LegendreBlock.Lines
