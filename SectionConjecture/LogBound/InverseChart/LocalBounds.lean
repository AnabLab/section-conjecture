import SectionConjecture.LogBound.InverseChart.GroupAgreement
import SectionConjecture.LogBound.InverseChart.BoundedGroup
import SectionConjecture.LogBound.TorusSamples.ScaledParameters

/-!
# Coefficients at the chosen completion

Trperiod 779–855. Transport the weight zero estimate at the selected
finite place back to the chart over the original ground field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open SAV Counterexample.Coordinates TorusSamples MvPowerSeries
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {K : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)} (D : FixedField K I)
  {J : Type}

theorem local_bound {L : ℝ} {f : MvPowerSeries J k} {g : MvPowerSeries J D.F}
    (he : MvPowerSeries.map D.F.val.toRingHom g = f) (hb : Ground.Bounded D.φ 0 g L)
    (d : J →₀ ℕ) (hd : d ≠ 0) : ‖algebraMap k ℂ_[p] (coeff d f)‖ ≤ 1 := by
  rw [Ground.Bounded, ite_eq_left rfl] at hb
  have h := hb (localPlace D.ξ) d (Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff _).not.mpr hd))
  rw [Emb.arch, ite_eq_right (by simp), Real.exp_zero] at h
  rw [← he, coeff_map]
  change ‖algebraMap (PadicAlgCl p) ℂ_[p] ((algebraMap k (PadicAlgCl p)).comp
    D.F.val.toRingHom (coeff d g))‖ ≤ 1
  rw [← D.agrees]
  exact (UniformSpace.Completion.norm_coe ((D.ξ.comp D.φ) (coeff d g))).trans_le h

theorem Evaluates.restrict {F : IntermediateField ℚ k} {f : MvPowerSeries J k}
    {g : MvPowerSeries J F} (he : MvPowerSeries.map F.val.toRingHom g = f)
    {x : J → ℂ_[p]} {y : ℂ_[p]} (h : Evaluates (algebraMap k ℂ_[p]) x f y) :
    Evaluates ((algebraMap k ℂ_[p]).comp F.val.toRingHom) x g y := by
  simpa only [Evaluates, ← he, coeff_map, RingHom.comp_apply] using h

end SectionConjecture.LogBound.InverseChart
