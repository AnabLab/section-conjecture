import SectionConjecture.LogBound.SeedEstimates.JetMarkedDiscs
import SectionConjecture.LogBound.SeedEstimates.BranchVelocity

/-!
# Reading the length of a marked leg from its base path

The same pullback identity holds at all times, including the middle
point where the lift is prescribed. On a sampled arc the norm test for
the disc is therefore exactly the smallness test on the selected units.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags Division
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

attribute [local instance] JetChart.atCentreAlgebra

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
/-- Apply at an arbitrary time of either marked leg. -/
theorem cover_slots (m : D₀.Mark) (q : M.Cover A →+* ℂ) (β : Localization.Away M.d →+* ℂ)
    (read : D₀.eval m = q.comp ((M.fromSpread A).comp ι))
    (above : q.comp (algebraMap (Localization.Away M.d) (M.Cover A)) = β) (j : Fin h) :
    c.ordinarySlots m j = β ((M.values.reindex (finCongr dim)).coord j).val := by
  have coord : U.toField hh hinj ((U.atCentre a).y (finCongr dim j)).val =
      D₀.val (c.entry (.inl j)) := by
    subst h
    rw [U.atCentre_unit, U.toField_algebraMap, c.value] <;> rfl
  change D₀.eval m (c.entry (.inl j)) = _
  rw [read, RingHom.comp_apply, RingHom.comp_apply, ← overlap _ _ coord]
  refine (congrArg q (M.fromSpread_apply A ((U.atCentre a).y (finCongr dim j)).val)).trans ?_
  exact RingHom.congr_fun above _

set_option maxHeartbeats 400000 in
/-- The input to `marked_discs` and the exact endpoint argument of
`FrameDisplacement` from the sampled base leg. Take `Δ` to be the
selected torus entries of `ComplexGraph.value` in `LogOn.marked_legs`. -/
theorem arc_leg_change (m : unitInterval → D₀.Mark)
    (q : unitInterval → M.Cover A →+* ℂ) (β : unitInterval → Localization.Away M.d →+* ℂ)
    (read : ∀ u, D₀.eval (m u) = (q u).comp ((M.fromSpread A).comp ι))
    (above : ∀ u, (q u).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = β u)
    (ψ : k →+* ℂ) (start : β 0 = ψ.comp M.zeroPoint) {r : ℝ} (pos : 0 < r)
    (small : ∀ u, (fun j => β u ((M.values.reindex (finCongr dim)).coord j).val -
      ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
        (World.inf (RingEquiv.refl ℂ)).disc (fun _ => r))
    (Δ : Fin h → ℂ)
    (last : ∀ j, β 1 ((M.values.reindex (finCongr dim)).coord j).val =
      ψ ((M.values.reindex (finCongr dim)).atOrigin j) + Δ j) :
    (∀ u, ‖c.ordinarySlots (m u) - c.ordinarySlots (m 0)‖ < r) ∧
      c.ordinarySlots (m 1) - c.ordinarySlots (m 0) = Δ := by
  have atTime (u) := cover_slots a dim c M ι overlap (m u) (q u) (β u) (read u) (above u)
  have origin (j : Fin h) : c.ordinarySlots (m 0) j =
      ψ ((M.values.reindex (finCongr dim)).atOrigin j) := by
    rw [atTime 0, start]
    rfl
  constructor
  · intro u
    refine (pi_norm_lt_iff pos).mpr fun j => ?_
    rw [Pi.sub_apply, atTime u, origin]
    exact small u j
  · funext j
    rw [Pi.sub_apply, atTime 1, origin, last, add_sub_cancel_left]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
