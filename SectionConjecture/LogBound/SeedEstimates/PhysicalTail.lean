import SectionConjecture.LogBound.SeedEstimates.CoverDiscSlots

/-!
# Restrict a marked path at the physical reading

The first part of the path selects the sheet. Its displacement need
not be exponentially small. Use only the last part to compare the
retained frame with its physical realization.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

attribute [local instance] JetChart.atCentreAlgebra


private theorem interval_tail (b : unitInterval) :
    ∃ u : C(unitInterval, unitInterval), u 0 = b ∧ u 1 = 1 ∧ ∀ t, b ≤ u t := by
  have pos (t : unitInterval) : 0 ≤ t.val * (1 - b.val) :=
    mul_nonneg t.property.1 (sub_nonneg.mpr b.property.2)
  let u : unitInterval → unitInterval := fun t => ⟨b.val + t.val * (1 - b.val),
    add_nonneg b.property.1 (pos t),
    by
      have h := mul_le_of_le_one_left (sub_nonneg.mpr b.property.2) t.property.2
      linarith⟩
  have cont : Continuous u := by
    unfold u
    fun_prop
  refine ⟨⟨u, cont⟩, ?_, ?_, fun t => le_add_of_nonneg_right (pos t)⟩
  · apply Subtype.ext
    change b.val + (0 : ℝ) * (1 - b.val) = b.val
    ring
  · apply Subtype.ext
    change b.val + (1 : ℝ) * (1 - b.val) = 1
    ring

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {U : ScalarOpen W.family} {T : W.family.B k}
    (a : U.At T) {K : IntermediateField ℚ ℂ} [Algebra k K]
    [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {D₀ : Desk K} {h d R : ℕ} {D : Module.Basis (Fin (n + (Vertical.model G).dim)) k W.E.total.ratLie}
    (dim : h = n + (Vertical.model G).dim)
    {t : FrameData ((U.flagData hh hinj D).inArity dim) d R} (c : JetChart t D₀)
    (M : (U.atCentre a).Pullback s) {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    (ι : D₀.A →+* A)
    (overlap : ∀ x y, U.toField hh hinj x = D₀.val y → algebraMap (Localization.Away U.h) A x = ι y)

include overlap

set_option maxHeartbeats 400000 in
/-- Read the final displacement on the original base, with the endpoint
and midpoint of the lifted path fixed before restricting its domain. -/
theorem physical_tail (m : C(unitInterval, D₀.Mark))
    (q : unitInterval → M.Cover A →+* ℂ) (β : unitInterval → Localization.Away M.d →+* ℂ)
    (read : ∀ u, D₀.eval (m u) = (q u).comp ((M.fromSpread A).comp ι))
    (above : ∀ u, (q u).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = β u)
    (b : unitInterval) {V : Set D₀.Mark} (inside : ∀ u, m u ∈ V)
    {r x : ℝ} (hr : 0 < r)
    (small : ∀ u, b ≤ u → ∀ j,
      let t := ((M.values.reindex (finCongr dim)).coord j).val
      ‖β u t - β b t‖ < r)
    (near : ∀ j,
      let t := ((M.values.reindex (finCongr dim)).coord j).val
      ‖β 1 t - β b t‖ ≤ Real.exp (-x)) :
    ∃ leg : C(unitInterval, D₀.Mark), leg 0 = m b ∧ leg 1 = m 1 ∧
      (∀ w, leg w ∈ V) ∧ (∀ w, ‖c.ordinarySlots (leg w) - c.ordinarySlots (leg 0)‖ < r) ∧
      ‖c.ordinarySlots (leg 1) - c.ordinarySlots (leg 0)‖ ≤ Real.exp (-x) := by
  obtain ⟨u, h₀, h₁, le⟩ := interval_tail b
  have atTime (w) := cover_slots a dim c M ι overlap (m w) (q w) (β w) (read w) (above w)
  refine ⟨m.comp u, congrArg m h₀, congrArg m h₁, fun w => inside (u w), ?_, ?_⟩
  · intro w
    refine (pi_norm_lt_iff hr).mpr fun j => ?_
    rw [Pi.sub_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, h₀, atTime, atTime]
    exact small (u w) (le w) j
  · refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun j => ?_
    rw [Pi.sub_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply, h₀, h₁, atTime, atTime]
    exact near j

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
