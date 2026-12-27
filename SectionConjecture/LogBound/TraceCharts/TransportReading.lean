import SectionConjecture.LogBound.TraceCharts.ReadPoint
import SectionConjecture.LogBound.PadicMatch.Base

/-!
# Reading the tape in the coordinates of the marked sample

Trperiod 982–1013 and trmean 316–323. The same automorphism of the
algebraic numbers aligns the tape for every label. Apply it to the
Taylor point and to every input before evaluating at the observed
embedding. This works for the convergent series and for the fallback
point, with no action on complex analytic values.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open MovingGates LocalSplitting Receiver PadicMatch
open scoped Classical

variable {k R I Z J : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype Z] [Fintype J] {q : R →+* qbar} {η : I → Option Z}
  {d : Axes J} {E : IntermediateField ℚ qbar}
  (u : Axes.Inputs d E Z) (g : qbar →+* qbar)

namespace MovingGates.Axes.Inputs

/-- Change the coefficient field of the inputs along the map of the tape. -/
def transport : Axes.Inputs d (E.map g.toRatAlgHom) Z where
  val i := up g (u.val i)
  valid i := by
    refine ⟨?_, ?_⟩
    · rw [support_up]
      exact (u.valid i).supp
    · intro a
      exact (E.map_mem_map g.toRatAlgHom).mpr ((u.valid i).field a)

end MovingGates.Axes.Inputs

variable [Algebra.FormallyUnramified (MvPolynomial I k) R]
  (l : Receiver.Lift k q η) (l' : Receiver.Lift k (g.comp q) η)

/-- Conjugating after substitution and substituting after conjugation agree
on every function of the paired cover. -/
theorem LocalSplitting.Receiver.Lift.read_transport (x : R) :
    l'.read (u.transport g) x = up g (l.read u x) := by
  have eq : l'.read (u.transport g) = (up g).comp (l.read u) := by
    refine puiseux_ext_of (R₀ := MvPolynomial I k) (l'.read_nonneg _) (fun y => ?_) ?_ ?_
    · rw [RingHom.comp_apply, support_up]
      exact l.read_nonneg u y
    · refine MvPolynomial.ringHom_ext (fun t => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, Lift.read_ground, up_C]
        rfl
      · change l'.read _ (coord k R i) = up g (l.read u (coord k R i))
        rw [Lift.read_coord, Lift.read_coord, map_add, up_C]
        cases h : η i with
        | none => rw [Option.elim_none, Option.elim_none, map_zero]; rfl
        | some j => rfl
    · intro a
      rw [RingHom.comp_apply, coeff_up, Lift.read_constant, Lift.read_constant]
      rfl
  exact RingHom.congr_fun eq x

namespace TraceCharts

/-- The observed embedding reads the transported arithmetic lift at
exactly the same complex point as the original tape. -/
theorem readPoint_transport {q₁ : R →+* qbar} (l₁ : Receiver.Lift k q₁ η)
    (he : q₁ = g.comp q) (τ : qbar →+* ℂ) (z : J → ℂ) :
    readPoint l₁ (u.transport g) τ z = readPoint l u (τ.comp g) z := by
  subst q₁
  have ha : (∀ x, Absolute τ z (l₁.read (u.transport g) x)) ↔
      ∀ x, Absolute (τ.comp g) z (l.read u x) := by
    simp only [Lift.read_transport u g l l₁, absolute_up]
  by_cases h : ∀ x, Absolute (τ.comp g) z (l.read u x)
  · refine RingHom.ext fun x => ?_
    rw [readPoint_apply _ _ _ (ha.mpr h), readPoint_apply _ _ _ h,
      Lift.read_transport u g l l₁, Puiseux.eval_up]
  · rw [readPoint, readPoint, dite_eq_right (mt ha.mp h), dite_eq_right h]
    rfl

end TraceCharts
end SectionConjecture.LogBound
