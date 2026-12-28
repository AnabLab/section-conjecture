import SectionConjecture.LogBound.LocalSplitting.InverseBudget
import SectionConjecture.LogBound.PriceChange.FibrePool

/-!
# The inverse slope on the clock axis

Trchoice 49–60. At the arc the left and right centres are fixed.
Pay once over their finite algebraic fibre. The constant does not
involve the height of a later divided point or the frame order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open OAI.AlgebraicGeometry.ZilberPink MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts MovingGates
open CompositeHeights (Airy)

/-- Read every lift at the same embedding, after choosing the cost
and before choosing the level or a particular occurrence. -/
theorem origin_budget {S : Bottom} (W : Coords S) {k R I Z : Type}
    [Field k] [CharZero k] [CommRing R] [Fintype I] [Fintype Z]
    [Algebra (MvPolynomial I k) R] [Algebra.Etale (MvPolynomial I k) R]
    (π : S.A →+* R) (η : I → Option Z) {A : Type} [Fintype A] (x : A → R →+* k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : k →+* qbar,
      ∃ b : Airy qbar, Emb.Budget b.val C ∧
        ∀ i (l : Lift k (χ.comp (x i)) η) v, (l.feasible W π).lowest v ≤ b v := by
  obtain ⟨F, K, hK, paid⟩ := lowest_budget (k := k) W π η
  let fee (i : A) := K * (1 + affineHeight (fun r : F => x i r.val))
  refine ⟨∑ i, fee i, Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans hK)
    (add_nonneg zero_le_one (affineHeight_nonneg _)), fun χ => ?_⟩
  let q := fun i => χ.comp (x i)
  let f (i : A) := (exists_lift (k := k) (q i) η).some
  let a (i : A) := ((f i).feasible W π).lowest
  let b := Airy.joint Finset.univ a
  refine ⟨b, ⟨b.light, b.nonneg, ?_⟩, ?_⟩
  · change Emb.mean qbar (fun v => ∑ i, (a i).val v) ≤ _
    rw [Emb.mean_sum Finset.univ (fun i => (a i).val)]
    refine Finset.sum_le_sum fun i _ => (paid (q i) (f i)).cost.trans ?_
    unfold fee
    simp only [q, RingHom.comp_apply, affineHeight_map, le_refl]
  intro i l v
  have eq : l = f i := by
    let _ : LinearOrder Z := LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective
    have he := (TorusCharts.Expansion.existsUnique _ _ (base_residue (k := k) (q i) η)).unique
      l.through (f i).through
    generalize f i = l' at *
    cases l
    cases l'
    simp only [mk.injEq]
    exact he
  rw [eq]
  exact Airy.le_joint Finset.univ a v (Finset.mem_univ i)

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
