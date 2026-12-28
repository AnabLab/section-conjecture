import Mathlib.LinearAlgebra.Dual.Lemmas
import SectionConjecture.LogBound.PeriodFlags.JetPartials
import SectionConjecture.LogBound.PeriodFlags.RelativeFlag

/-!
# Checking the differential comparison on the chart coordinates

A derivation with values in an extension is detected by its compositions
with linear functionals. The spanning property over the original field
therefore suffices even for the comparison of two meromorphic germs.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

variable {K B : Type} [Field K] [CharZero K] [CommRing B] [Algebra ℚ B]
    {h : ℕ} (S : FlagData K h)

/-- Agreement on the coordinates implies agreement on the entire
function field. There is no finite-dimensionality condition on B. -/
theorem FlagData.deriv_ext (σ : K →+* B) (δ : Derivation ℚ K K)
    (Δ : Derivation ℚ B B) (test : ∀ l, Δ (σ (S.y l)) = σ (δ (S.y l))) (a : K) :
    Δ (σ a) = σ (δ a) := by
  let := σ.toAlgebra
  have : IsScalarTower ℚ K B :=
    .of_algebraMap_eq' (Subsingleton.elim _ _)
  let E := Δ.compAlgebraMap K - (Algebra.linearMap K B).compDer δ
  have hE (l : Fin h) : E (S.y l) = 0 := sub_eq_zero.mpr (test l)
  suffices E a = 0 from sub_eq_zero.mp this
  apply (Module.forall_dual_apply_eq_zero_iff K (E a)).mp
  intro φ
  have hf : φ.compDer E = 0 := by
    rw [S.span (φ.compDer E)]
    apply Finset.sum_eq_zero
    intro l _
    change φ (E (S.y l)) • S.δ l = 0
    rw [hE, map_zero, zero_smul]
  exact DFunLike.congr_fun hf a

open MvPowerSeries

/-- The prescribed chart y = centre + X forces the comparison on
every coefficient, including all higher covariant rows. -/
theorem FlagData.deriv_series {L : Type} [Field L] [CharZero L]
    (σ : K →+* B) (ι : MvPowerSeries (Fin h) L →+* B)
    (Δ : Fin h → Derivation ℚ B B)
    (hι : ∀ j x, Δ j (ι x) = ι (jetPartial j x))
    (c : Fin h → L) (hc : ∀ j, σ (S.y j) = ι (C (c j) + X j)) (j : Fin h) (a : K) :
    Δ j (σ a) = σ (S.δ j a) := by
  apply S.deriv_ext σ (S.δ j) (Δ j) _ a
  intro l
  rw [S.δ_y, hc l, hι]
  change ι (pderiv j (C (c l) + X l)) = _
  by_cases hj : j = l
  · subst l
    simp
  · simp [hj, Ne.symm hj]

end SectionConjecture.LogBound.PeriodFlags
