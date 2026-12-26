import SectionConjecture.LogBound.LocalSplitting.ReceiverControl
import SectionConjecture.LogBound.LocalSplitting.ReceiverInputs

/-!
# Applying the coefficient estimates to both chart rings

Trmark 119–141. A common depth for the moved coordinates is selected
by the marked base. The ordinary chart on the two arguments then
selects the input depth. The estimates apply to either centre.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds HodgeBounds CompositeHeights
open MvPowerSeries MarkedCharts MovingGates Specialize
open Real (exp)
open scoped Classical

variable {S : Bottom} (W : Coords S) {k R I Z J : Type}
  [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R] [Fintype Z] [Fintype J]
  {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η) (π : S.A →+* R)

omit [Fintype Z] in
theorem Lift.onChart : OnChart k I l.map where
  ground a := by
    refine ⟨ground I q a, ?_⟩
    simpa only [RingHom.comp_apply, base, MvPolynomial.eval₂Hom_C]
      using RingHom.congr_fun l.through.1 (MvPolynomial.C a)
  coord i := by
    refine ⟨q (coord k R i), η i, ?_⟩
    simpa [base, coord] using RingHom.congr_fun l.through.1 (MvPolynomial.X i)

theorem Lift.control [Algebra.Etale (MvPolynomial I k) R] :
    Nonempty (Control l.map (π ∘ W.u)) :=
  l.onChart.control _

/-- The ordinary series underlying the marked base map. -/
def marked (p : S.A →+* qbar) : S.A →+* MvPowerSeries W.Var qbar :=
  (MvPowerSeries.rename (R := qbar) some).toRingHom.comp (W.taylor p)

theorem marked_control (p : S.A →+* qbar) :
    Nonempty (Control (marked W p) W.u) := by
  let _ : Algebra (MvPolynomial W.V ℚ) S.A :=
    (MvPolynomial.aeval (R := ℚ) W.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial W.V ℚ) S.A := W.etale
  apply OnChart.control (k := ℚ) (I := W.V)
  constructor
  · intro a
    refine ⟨algebraMap ℚ qbar a, ?_⟩
    change marked W p (MvPolynomial.aeval W.u (MvPolynomial.C a)) = _
    rw [MvPolynomial.aeval_C]
    exact RingHom.congr_fun (RingHom.ext_rat
      ((marked W p).comp (algebraMap ℚ S.A)) (C.comp (algebraMap ℚ qbar))) a
  · intro i
    refine ⟨p (W.u i), some (some i), ?_⟩
    change marked W p (MvPolynomial.aeval W.u (MvPolynomial.X i)) = _
    simp [marked, W.taylor_u, MvPowerSeries.rename_C, MvPowerSeries.rename_X]

namespace Control

variable (D : Control l.map (π ∘ W.u))

theorem contains_increment (j : W.Var) (hj : j ∈ Axes.moved W) :
    ∃ i, sew Z qbar (D.w i) = (l.increments W π).val j := by
  cases j with
  | none => exact absurd rfl ((Axes.mem_moved W _).mp hj).1
  | some j =>
    obtain ⟨i, hi⟩ := D.includes j
    refine ⟨i, ?_⟩
    rw [hi, map_sub, sew_C, Lift.increments_apply]
    have h := RingHom.congr_fun l.through.2 (π (W.u j))
    rw [RingHom.comp_apply] at h
    rw [Function.comp_apply, h]
    rfl

theorem increments_bound (v : Emb qbar) (j : W.Var) (hj : j ∈ Axes.moved W)
    (a : Z → ℤ) (_ : a ∈ ((l.increments W π).val j).support) :
    v.abv (((l.increments W π).val j).coeff a) ≤ exp (D.slope v * ∑ i, (a i : ℝ)) := by
  obtain ⟨i, e⟩ := D.contains_increment W l π j hj
  rw [← e]
  exact D.estimate v i a

variable {E : IntermediateField ℚ qbar} {d : Axes J} (u : Axes.Inputs d E Z)

include D in
theorem plug_field [FiniteDimensional ℚ E] :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧
      ∀ j ∈ (u.plug (l.increments W π)).moved,
        ∀ i, ((u.plug (l.increments W π)).U j).coeff i ∈ K := by
  have := D.finite
  refine ⟨E ⊔ D.field, inferInstance, ?_⟩
  apply d.change_field (l.increments W π) u.subst rfl (Finset.Subset.refl _)
  · intro j hj a
    obtain ⟨i, e⟩ := D.contains_increment W l π j hj
    rw [← e]
    exact (show D.field ≤ E ⊔ D.field from le_sup_right) (D.in_field i a)
  · intro j _ a
    exact (show E ≤ E ⊔ D.field from le_sup_left) (mem_coeffIn.mp (u.valid j).field a)

variable (B : Control (marked W (q.comp π)) W.u) (v : Emb qbar) (z : J → completedAt v.base)

/-- Both chart rings converge at the auxiliary tuple. The bounds
on the retained variables are only needed at this one tuple. -/
theorem both_absolute {r : ℝ} (hr : 0 ≤ r)
    (hB : chartDepth W.Var (B.slope v) 0 ≤ r)
    (hw : Within v z u (chartDepth Z (D.slope v) r))
    (hc : ‖z d.cusp‖ ≤ exp (-r)) (hs : ‖z d.sigma‖ ≤ exp (-r)) :
    (∀ x, Absolute v.cHom z (l.read u x)) ∧
    (∀ x, Absolute v.cHom z ((u.plug (l.increments W π)).run (W.baseSeries (q.comp π) x))) := by
  let s := u.plug (l.increments W π)
  have ha (j : W.Var) (hj : j ∈ s.moved) :
      Absolute v.cHom z (s.U j) ∧ termNorm v.cHom z (s.U j) ≤ exp (-r) := by
    have hh := hw.increment hr (l.increments W π) (D.increments_bound W l π v) hj
    have hp := (l.increments W π).nonneg j hj
    exact ⟨(hh.1.value (fun i hi k _ => hp i hi k)).1, hh.2⟩
  refine ⟨D.absolute u.subst v z (fun j _ => (hw j).1) ?_,
    B.absolute s v z (fun j hj => (ha j hj).1) ?_⟩
  · intro j
    rw [majPt, ite_eq_left (show j ∈ u.subst.moved from Finset.mem_univ j)]
    refine (hw j).2.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    unfold chartDepth
    linarith
  · intro j
    refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hB))
    rw [majPt]
    split
    · exact (ha j ‹_›).2
    · rename_i hj
      rcases Axes.kept W hj with rfl | rfl
      · exact hc
      · exact hs

end Control
end SectionConjecture.LogBound.LocalSplitting.Receiver
