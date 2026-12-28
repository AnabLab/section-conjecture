import SectionConjecture.LogBound.TorusExpansion.InvariantSubst

/-!
# Pulling invariant forms back to the formal neighbourhood

Differentiate the sum in the second variable at the origin. The
velocity matrix times the translation Jacobian is its constant value.
In a compatible Lie frame that value is the identity, and the matrix
is the differential of the primitive.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical AlgebraicGeometry OAI.NumberTheory.Transcendence
open InverseChart FormalExtension MvPowerSeries

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
    {W : Vertical.Universal G n} {s : W.family.Normalized O} {u : σ → O.R}
    {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}
    (P : Primitive s e) {Y : W.family.B (MvPowerSeries (Fin r) k)}
    (hY : Presents s e X Y)

include hY in
set_option maxHeartbeats 400000 in
theorem velocity_translation (ℓ : Module.Dual k W.E.total.ratLie) (j : Fin r) :
    ∑ l, velocity ℓ Y l * P.law.group.jacobian l j = C (constantCoeff (velocity ℓ Y j)) := by
  let a := Function.Embedding.sectR (0 : Fin 2) (Fin r)
  let b' := Function.Embedding.sectR (1 : Fin 2) (Fin r)
  have hab (l : Fin r) : b' l ∉ Set.range a := by simp [a, b']
  obtain ⟨L, R, hL, hR, hsum⟩ := id P.law
  have hk := congrArg (killCompl a) (velocity_subst hY hsum ℓ (b' j))
  rw [velocity_add, velocity_off_axis (a := a) hY hL ℓ (hab j), zero_add,
    velocity_axes (a := b') hY hR ℓ j, killCompl_subst_X_of_notMem a hab] at hk
  rw [hk, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  exact congrArg₂ (· * ·) (P.law.group.killCompl_subst_law (velocity ℓ Y i)).symm
    (P.law.group.killCompl_pderiv_law i j).symm

include hY in
theorem velocity_log (D : Module.Basis (Fin r) k W.E.total.ratLie)
    (h0 : ∀ i j, constantCoeff (velocity (D.coord i) Y j) = if i = j then 1 else 0)
    (i j : Fin r) :
    velocity (D.coord i) Y j = pderiv j (P.ℓ i) := by
  let V := Matrix.of fun i j => velocity (D.coord i) Y j
  have hv : V * P.law.group.jacobian = 1 := by
    ext l m : 1
    rw [Matrix.mul_apply, Matrix.one_apply]
    change ∑ t, velocity (D.coord l) Y t * P.law.group.jacobian t m = _
    rw [velocity_translation P hY, h0]
    split <;> simp
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp P.law.group.isUnit_jacobian
  have he : V = P.law.group.jacobian⁻¹ := by
    calc
      V = V * (P.law.group.jacobian * P.law.group.jacobian⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hu, mul_one]
      _ = _ := by rw [← mul_assoc, hv, one_mul]
  rw [differential P.log]
  exact congrFun (congrFun he i) j

include hY in
theorem velocity_log_subst (D : Module.Basis (Fin r) k W.E.total.ratLie)
    (h0 : ∀ i j, constantCoeff (velocity (D.coord i) Y j) = if i = j then 1 else 0)
    {p : Fin r → MvPowerSeries T k} {Z : W.family.B (MvPowerSeries T k)}
    (hp : Presents s e p Z) (i : Fin r) (j : T) :
    velocity (D.coord i) Z j = pderiv j (subst p (P.ℓ i)) := by
  rw [velocity_subst hY hp, pderiv_subst_eq_sum (hasSubst_of_constantCoeff_zero hp.centered)]
  exact Finset.sum_congr rfl fun l _ => by rw [velocity_log P hY D h0]

end SectionConjecture.LogBound.TorusExpansion
