import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import SectionConjecture.LogBound.PeriodFlags.GenericFrame

/-!
# Descending the jet data through the chosen field embedding

For #2719 and #2721, trperiod 1129–1157. It suffices to retain the
coordinates and the first logarithmic derivatives. Every derivative
row then agrees after embedding the smaller field back into the
scalar function field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence FieldDerivation
open PeriodBounds.MarkedSystems.FormalFlags Matrix

variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E] {h : ℕ}

/-- Agreement on the ordered coordinates and the matrix of logarithmic
derivatives in their dual basis. -/
structure JetOver (σ : F →+* E) (T : FlagData F h) (S : FlagData E h) : Prop where
  coord : ∀ i, σ (T.y i) = S.y i
  log : ∀ j i, σ (T.dlog (T.δ j) i) = S.dlog (S.δ j) i

namespace JetOver

variable {T : FlagData F h} {S : FlagData E h} {σ : F →+* E}

private theorem ext_deriv {D d : Derivation ℚ E E} (e : ∀ i, D (S.y i) = d (S.y i)) :
    D = d := by
  exact (S.span D).trans ((Finset.sum_congr rfl fun i _ => by rw [e i]).trans (S.span d).symm)

private def logarithm (y : Fin h → F) (g : Fin h → Fin h → F) :
    Derivation ℚ F F →ₗ[F] (Fin h → F) where
  toFun D j := ∑ i, D (y i) * g i j
  map_add' D d := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c D := by ext; simp [Finset.mul_sum, mul_assoc]

/-- Descent before forming the connection or any jet of positive order. -/
theorem descend (S : FlagData E h) (hy : AlgebraicIndependent ℚ S.y)
    (σ : F →+* E) (y : Fin h → F) (h₀ : ∀ i, σ (y i) = S.y i)
    (g : Fin h → Fin h → F) (h₁ : ∀ j i, σ (g j i) = S.dlog (S.δ j) i) :
    ∃ T : FlagData F h, T.y = y ∧ JetOver σ T S := by
  have ind : AlgebraicIndependent ℚ y := by
    apply AlgebraicIndependent.of_comp σ.toRatAlgHom
    rw [show σ.toRatAlgHom ∘ y = S.y from funext h₀]
    exact hy
  have rigid (D : Derivation ℚ F F) (hz : ∀ j, D (y j) = 0) : D = 0 := by
    let := σ.toAlgebra
    obtain ⟨d, hd, _⟩ := extend_derivation (E := E) algebraicIndependent_empty D 0
    have eq : d = 0 := by
      apply ext_deriv (S := S)
      intro i
      rw [← h₀]
      exact (hd _).trans (by rw [hz, map_zero]; rfl)
    ext x
    apply σ.injective
    exact (hd x).symm.trans (by rw [eq]; simp)
  refine ⟨FlagData.ofCoordinates y ind rigid (logarithm y g), rfl, h₀, ?_⟩
  intro j i
  change σ (∑ l, dualDeriv ind j (y l) * g l i) = _
  simpa [dualDeriv_apply] using h₁ j i

/-- Enlarge the field of the same ordered coordinates. The given
rigidity says these coordinates still detect all derivations, as on
a generically étale cover. -/
theorem ascend (T : FlagData F h) (σ : F →+* E)
    (hy : AlgebraicIndependent ℚ T.y)
    (rigid : ∀ D : Derivation ℚ E E, (∀ j, D (σ (T.y j)) = 0) → D = 0) :
    ∃ S : FlagData E h, JetOver σ T S := by
  have ind : AlgebraicIndependent ℚ (σ ∘ T.y) := hy.map' (f := σ.toRatAlgHom) σ.injective
  let g := fun j i => σ (T.dlog (T.δ j) i)
  refine ⟨FlagData.ofCoordinates _ ind rigid (logarithm (σ ∘ T.y) g), fun _ => rfl, ?_⟩
  intro j i
  change g j i = ∑ l, dualDeriv ind j ((σ ∘ T.y) l) * g l i
  simp only [dualDeriv_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (a : JetOver σ T S)

include a in
theorem deriv (j : Fin h) (x : F) : σ (T.δ j x) = S.δ j (σ x) := by
  let := σ.toAlgebra
  obtain ⟨D, hD, _⟩ := extend_derivation (E := E) algebraicIndependent_empty (T.δ j) 0
  have eq : D = S.δ j := by
    apply ext_deriv (S := S)
    intro i
    rw [S.δ_y, ← a.coord]
    exact (hD _).trans (by rw [T.δ_y]; split <;> simp)
  exact (hD x).symm.trans (congrArg (fun d : Derivation ℚ E E => d (σ x)) eq)

include a

/-- The connection in the coordinate directions, including all copies of
the second block, is the original one after extension of scalars. -/
theorem connection (d R : ℕ) (j : Fin h) (p q : Ix h d R) :
    σ (conn T d R (T.δ j) p q) = conn S d R (S.δ j) p q := by
  cases p <;> cases q <;>
    simp [conn, connV, connD, Matrix.sum_apply, smul_eq_mul, map_sum, diffMat, apply_ite σ,
      a.log, a.coord, a.deriv]

private theorem iterate (d R : ℕ) (w : List (Fin h)) (μ : Request h d) (p : Ix h d R) :
    σ (word (rowCovAt T d R) w (row d R μ) p) =
      word (rowCovAt S d R) w (row d R μ) p := by
  induction w generalizing p with
  | nil => simp [row, Pi.single_apply, apply_ite σ]
  | cons j w ih =>
    simp only [word_cons, LinearMap.comp_apply, rowCovAt, rowCov, LinearMap.coe_mk,
      AddHom.coe_mk, Pi.sub_apply, Function.comp_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, map_sub, map_sum, map_mul, a.deriv, ih, a.connection]

/-- Agreement at every jet order with one field and a single embedding.
The finite tests for the generic flag therefore use the same rows. -/
theorem jets (d R l : ℕ) : (rows T d R l).map σ = rows S d R l := by
  ext p q
  exact a.iterate d R (List.ofFn p.2.2) p.1 q

end JetOver
end SectionConjecture.LogBound.PeriodFlags
