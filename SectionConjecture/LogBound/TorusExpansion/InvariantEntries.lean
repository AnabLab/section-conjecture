import SectionConjecture.LogBound.TorusExpansion.InvariantOrigin

/-!
# The tape logarithm and the invariant forms on the scalar chart

The selected entries of the chart logarithm are exactly the formal
primitive in the order of the Lie basis. Each partial derivative is
the expansion of a coefficient in the ring of the scalar open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical AlgebraicGeometry OAI.NumberTheory.Transcendence
open InverseChart FormalExtension MvPowerSeries TorusCharts

variable {k σ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r h : ℕ}
    {W : Vertical.Universal G n} {s : W.family.Normalized O} {u : σ → O.R}
    {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r} (P : Primitive s e)
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}

theorem chartLog_selected (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i))
    (p : Fin r → MvPowerSeries (Fin h) k) (i : Fin r) :
    P.chartLog u p (lie i) = subst p (P.ℓ i) := by
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [hlie, Equiv.symm_apply_apply]
  cases i with
  | inl j =>
    rw [Sum.map_inl, Primitive.chartLog, Sum.elim_inl]
    simp only [Parameters.slope, ← b.selected, Module.Basis.repr_self]
    rw [Finset.sum_eq_single j (fun j' _ hj => by
        rw [Finsupp.single_eq_of_ne hj, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, one_smul]
  | inr l => rfl

theorem chartLog_velocity (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i))
    (hD : CompatibleFrame s e D) {p : Fin r → MvPowerSeries (Fin h) k}
    {Z : W.family.B (MvPowerSeries (Fin h) k)} (hp : Presents s e p Z)
    (j : Fin h) (i : Fin r) :
    pderiv j (P.chartLog u p (lie i)) = velocity (D.coord i) Z j := by
  obtain ⟨Y, hY⟩ := P.law.specialize (p := X) fun i => constantCoeff_X _
  rw [chartLog_selected P hlie]
  exact (velocity_log_subst P hY D (velocity_origin hD hY) hp i j).symm

variable {τ : Type} {T : W.family.B k} (U : ScalarChart (V := W.family) T τ)

set_option maxHeartbeats 400000 in
theorem chartLog_coord (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i))
    (hD : CompatibleFrame s e D) {z : Fin h → Localization.Away U.h}
    (hz : (algebraMap k (Localization.Away U.h)).FormalChart z)
    (F : Localization.Away U.h →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F (z i) = C (U.centre (z i)) + X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      (U.fullPoint - W.family.map (Algebra.ofId k _) T))) (j : Fin h) (i : Fin r) :
    pderiv j (P.chartLog u p (lie i)) =
      F (hz.basis.repr (AGp.invariant (D.coord i) U.fullPoint) j) := by
  rw [chartLog_velocity P hlie hD hp]
  exact invariant_inverse (G := W.E.total) hz U.centre F hF (D.coord i) U.fullPoint T j

end SectionConjecture.LogBound.TorusExpansion
