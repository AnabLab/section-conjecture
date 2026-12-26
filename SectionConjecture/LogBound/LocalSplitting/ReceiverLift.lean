import SectionConjecture.LogBound.TorusCharts.FormalLifts
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.MovingGates.ChartInputs

/-!
# Ordinary chart increments at the two centres

Trperiod 982–1013 and trmark 119–141. Work on a single étale chart
in the designated and common coordinates. Each parameter is either
fixed at its value at the centre or varied by an ordinary formal
variable. The line and σ have their own axes in the eventual marking.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open TorusCharts
open scoped Classical

namespace Receiver

variable {k I R Z : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]

/-- The i-th coordinate function of the étale chart. -/
def coord (k R : Type) [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R] (i : I) : R :=
  algebraMap (MvPolynomial I k) R (MvPolynomial.X i)

/-- Restriction of a point to the ground ring. -/
def ground (I : Type) [Algebra (MvPolynomial I k) R] (q : R →+* qbar) : k →+* qbar :=
  (q.comp (algebraMap (MvPolynomial I k) R)).comp MvPolynomial.C

/-- The coordinates labelled by none are held fixed. -/
def base (q : R →+* qbar) (η : I → Option Z) :
    MvPolynomial I k →+* MvPowerSeries Z qbar :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C.comp (ground I q)) fun i =>
    MvPowerSeries.C (q (coord k R i)) + (η i).elim 0 MvPowerSeries.X

theorem base_residue (q : R →+* qbar) (η : I → Option Z) :
    q.comp (algebraMap (MvPolynomial I k) R) = MvPowerSeries.constantCoeff.comp
      (base (k := k) q η) := by
  refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
  · simp [base, ground]
  · cases hi : η i <;> simp [base, coord, hi]

variable [Fintype Z]

/-- A Taylor lift at the specified point with the given frozen axes. -/
structure Lift (k : Type) [CommRing k] [Algebra (MvPolynomial I k) R]
    (q : R →+* qbar) (η : I → Option Z) where
  map : R →+* MvPowerSeries Z qbar
  through : Expansion.Through (base (k := k) q η) q map

theorem exists_lift [Algebra.Etale (MvPolynomial I k) R] (q : R →+* qbar) (η : I → Option Z) :
    Nonempty (Lift k q η) := by
  let _ : LinearOrder Z := LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective
  obtain ⟨f, hf⟩ := (Expansion.existsUnique _ _ (base_residue (k := k) q η)).exists
  exact ⟨f, hf⟩

namespace Lift

variable {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η)

/-- The ordinary series in Puiseux notation. -/
def series : R →+* Puiseux Z qbar := (sew Z qbar).comp l.map

theorem nonneg (a : R) : ∀ i ∈ (l.series a).support, 0 ≤ i := by
  intro i hi
  by_contra h
  exact hi (coeff_sew_of_not_nonneg (l.map a) h)

theorem constant (a : R) : (l.series a).coeff 0 = q a := by
  rw [series, RingHom.comp_apply, coeff_zero_sew]
  exact RingHom.congr_fun l.through.2 a

theorem on_ground (x : k) :
    l.series (algebraMap (MvPolynomial I k) R (MvPolynomial.C x)) =
      HahnSeries.C (ground I q x) := by
  have hm := RingHom.congr_fun l.through.1 (MvPolynomial.C x)
  simp only [RingHom.comp_apply, base, MvPolynomial.eval₂Hom_C] at hm
  rw [series, RingHom.comp_apply, hm, sew_C]

theorem on_coord (i : I) :
    l.series (coord k R i) = HahnSeries.C (q (coord k R i)) +
      (η i).elim 0 (fun j => HahnSeries.single (Pi.single j 1) 1) := by
  have hm := RingHom.congr_fun l.through.1 (MvPolynomial.X i)
  simp [base] at hm
  rw [series, RingHom.comp_apply, show l.map (coord k R i) = _ from hm, map_add, sew_C]
  cases η i <;> simp [sew_X]

variable {S : Bottom} (W : Coords S) (π : S.A →+* R)

/-- Pull back each base coordinate and subtract its constant. -/
def increments : Axes.Increments W Z where
  val j := j.elim 0 fun i => l.series (π (W.u i)) - HahnSeries.C (q (π (W.u i)))
  nonneg := by
    rintro (_ | i) hj a ha
    · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
    · change a ∈ (l.series _ - HahnSeries.C _).support at ha
      by_cases h : a = 0
      · exact h.ge
      apply l.nonneg (π (W.u i)) a
      simpa [HahnSeries.mem_support, HahnSeries.coeff_sub, h] using ha
  zero := by
    rintro (_ | i) hj
    · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
    · simp [constant]

theorem increments_apply (i : Fin (W.g + 1)) :
    (l.increments W π).val (some i) =
      l.series (π (W.u i)) - HahnSeries.C (q (π (W.u i))) := rfl

variable {J : Type} [Fintype J] {E : IntermediateField ℚ qbar} {d : Axes J}
  (u : Axes.Inputs d E Z)

/-- The full expansion with the ordinary argument tuple substituted. -/
def read : R →+* Puiseux J qbar :=
  u.subst.hom.comp (l.series.codRestrict u.subst.Rooted fun x i hi j _ => l.nonneg x i hi j)

theorem read_nonneg (x : R) : ∀ j ∈ (l.read u x).support, 0 ≤ j :=
  run_support_nonneg u.subst (l.nonneg x)

theorem read_constant (x : R) : (l.read u x).coeff 0 = q x :=
  (coeff_run_zero u.subst _).trans (l.constant x)

theorem read_ground (x : k) :
    l.read u (algebraMap (MvPolynomial I k) R (MvPolynomial.C x)) =
      HahnSeries.C (ground I q x) := by
  change u.subst.run (l.series _) = _
  rw [on_ground, Subst.run_C]

theorem read_coord (i : I) :
    l.read u (coord k R i) = HahnSeries.C (q (coord k R i)) + (η i).elim 0 u.val := by
  change u.subst.run (l.series _) = _
  rw [on_coord, Subst.run_add, Subst.run_C]
  cases η i with
  | none => rw [Option.elim_none, Option.elim_none, Subst.run_zero]
  | some j =>
    rw [Option.elim_some, Option.elim_some, Subst.run_single_moved _
      (show j ∈ u.subst.moved from Finset.mem_univ _)]
    rfl

theorem plug_series (i : Fin (W.g + 1)) :
    (u.plug (l.increments W π)).U (some i) + HahnSeries.C (q (π (W.u i))) =
      l.read u (π (W.u i)) := by
  rw [Axes.Inputs.plug_U, increments_apply, ← Subst.run_C u.subst (q (π (W.u i))),
    ← Subst.run_add, sub_add_cancel]
  rfl

end Lift
end Receiver
end SectionConjecture.LogBound.LocalSplitting
