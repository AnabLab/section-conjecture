import SectionConjecture.Foundations.MvFormalGroupLog

/-!
# Differential of the formal logarithm

Trperiod 779–815. Differentiate the additive identity in the
second block and then set that block to zero. The inverse Jacobian
of translation controls the derivatives of the logarithm.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open MvPowerSeries MvFormalGroup

variable {k : Type} [Field k] {r : ℕ} {F : MvFormalGroup k r}
  {ℓ : Fin r → MvPowerSeries (Fin r) k}

theorem differential (h : F.IsLogarithm (RingHom.id k) ℓ) (i j : Fin r) :
    pderiv j (ℓ i) = F.jacobian⁻¹ i j := by
  let D := Matrix.of fun i j => pderiv j (ℓ i)
  have hd : D * F.jacobian = 1 := by
    ext i j : 1
    let a := Function.Embedding.sectR (0 : Fin 2) (Fin r)
    let b := Function.Embedding.sectR (1 : Fin 2) (Fin r)
    have hab (l : Fin r) : b l ∉ Set.range a := by simp [a, b]
    have he := h.2.2 i
    have hm (f : MvPowerSeries (Fin 2 × Fin r) k) : f.map (RingHom.id k) = f := by
      ext d
      rw [coeff_map]; rfl
    simp only [hm] at he
    change subst F.law (ℓ i) = subst (fun j => X (R := k) (a j)) (ℓ i) +
      subst (fun j => X (R := k) (b j)) (ℓ i) at he
    rw [Matrix.mul_apply]
    change ∑ l, pderiv l (ℓ i) * F.jacobian l j = _
    rw [← F.killCompl_pderiv_subst_law, he, map_add]
    change killCompl a (pderiv (b j) _ + pderiv (b j) _) = _
    rw [pderiv_subst_X_embedding_of_notMem a _ (hab j), zero_add, pderiv_subst_X_embedding b,
      killCompl_subst_X_of_notMem a hab, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv,
      zero_add, h.2.1, Matrix.one_apply]
    simp [eq_comm]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp F.isUnit_jacobian
  have he : D = F.jacobian⁻¹ := by
    calc
      D = D * (F.jacobian * F.jacobian⁻¹) := by rw [Matrix.mul_nonsing_inv _ hu, mul_one]
      _ = F.jacobian⁻¹ := by rw [← mul_assoc, hd, one_mul]
  exact congrFun (congrFun he i) j

end
end SectionConjecture.LogBound.FormalExtension
