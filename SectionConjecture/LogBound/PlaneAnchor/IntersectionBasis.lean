import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A primitive loop basis from intersection numbers

This proves C2 step 5 of the plan on issue #2721, as formulated in issue #3337.
The inverse integral intersection matrix supplies characters dual to the given loops;
the rational rank bound makes their cohomology classes a basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Integral

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti

/-- The rows are waists, component cycles and graph lifts, in that order.
Integral intersection characters and a rational rank bound give both loop
hypotheses of `lattice_at_loops` for this very family. -/
theorem basis_of_intersections {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)
    (x : X.pt s) [PathConnectedSpace (X.pt s)]
    {G B : Type} [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    [FiniteDimensional ℚ ((Cell.single X).HB s ℚ 1)]
    (hr : finrank ℚ ((Cell.single X).HB s ℚ 1) ≤ Fintype.card (G ⊕ B ⊕ G))
    (p : (G ⊕ B ⊕ G) → Path x x)
    (χ : (G ⊕ B ⊕ G) → (Additive (FundamentalGroup (X.pt s) x) →+ ℤ))
    (M : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℤ)
    (hM : ∀ i j, M i j = χ j (loopClass (p i)))
    (hw : M.toBlocks₁₁ = 1) (hw0 : M.toBlocks₁₂ = 0)
    (hb : IsUnit M.toBlocks₂₂.toBlocks₁₁) (hb0 : M.toBlocks₂₂.toBlocks₁₂ = 0)
    (hg : M.toBlocks₂₂.toBlocks₂₂ = 1) :
    ∃ d : Basis (G ⊕ B ⊕ G) ℚ ((Cell.single X).HB s ℚ 1),
      (∀ i j, loopValue (p i) (Cell.singleB s ℚ 1 X (d j)) = if j = i then 1 else 0) ∧
      ∀ q : Path x x, ∃ a : (G ⊕ B ⊕ G) → ℤ, ∀ u : cohom ℚ (X.pt s) 1,
        loopValue q u = ∑ i, (a i : ℚ) * loopValue (p i) u := by
  classical
  have hdet₂ : IsUnit M.toBlocks₂₂.det := by
    have he : M.toBlocks₂₂.det = M.toBlocks₂₂.toBlocks₁₁.det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.toBlocks₂₂]
      rw [hb0, hg, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    rw [he]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hb
  have hdet : IsUnit M.det := by
    have he : M.det = M.toBlocks₂₂.det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
      rw [hw, hw0, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
    rwa [he]
  let ψ (j : G ⊕ B ⊕ G) : Additive (FundamentalGroup (X.pt s) x) →+ ℤ :=
    ∑ k, M⁻¹ k j • χ k
  have hψ (i j : G ⊕ B ⊕ G) :
      ψ j (loopClass (p i)) = if j = i then 1 else 0 := by
    calc
      _ = ∑ k, M i k * M⁻¹ k j := by simp [ψ, hM, mul_comm]
      _ = (M * M⁻¹) i j := rfl
      _ = _ := by rw [Matrix.mul_nonsing_inv M hdet]; simp [Matrix.one_apply, eq_comm]
  let c (j : G ⊕ B ⊕ G) : cohom ℚ (X.pt s) 1 :=
    (characterEquiv (R := ℚ) x).symm ((Int.castAddHom ℚ).comp (ψ j))
  have hc (j : G ⊕ B ⊕ G) (q : Path x x) :
      loopValue q (c j) = (ψ j (loopClass q) : ℚ) := by
    change characterEquiv (R := ℚ) x (c j) (loopClass q) = _
    simp [c]
  let v (j : G ⊕ B ⊕ G) : (Cell.single X).HB s ℚ 1 :=
    (Cell.singleB s ℚ 1 X).symm (c j)
  have hv (j : G ⊕ B ⊕ G) (q : Path x x) :
      loopValue q (Cell.singleB s ℚ 1 X (v j)) = (ψ j (loopClass q) : ℚ) := by
    simpa only [v, LinearEquiv.apply_symm_apply] using hc j q
  have hdual (i j : G ⊕ B ⊕ G) :
      loopValue (p i) (Cell.singleB s ℚ 1 X (v j)) = if j = i then 1 else 0 := by
    rw [hv, hψ]
    split_ifs <;> simp
  let f (q : Path x x) : (Cell.single X).HB s ℚ 1 →ₗ[ℚ] ℚ :=
    { toFun := fun u ↦ loopValue q (Cell.singleB s ℚ 1 X u)
      map_add' := by intro u w; simp
      map_smul' := by intro a u; simp }
  have hli : LinearIndependent ℚ v :=
    LinearIndependent.of_pairwise_dual_eq_zero_one v (fun i ↦ f (p i))
      (by intro i j hij; simp [f, hdual, hij.symm])
      (by intro i; simp [f, hdual])
  let d : Basis (G ⊕ B ⊕ G) ℚ ((Cell.single X).HB s ℚ 1) :=
    basisOfLinearIndependentOfCardEqFinrank' v hli
      (Nat.le_antisymm hli.fintype_card_le_finrank hr)
  have hd (j : G ⊕ B ⊕ G) : d j = v j := by
    simp [d]
  refine ⟨d, ?_, ?_⟩
  · intro i j
    rw [hd, hdual]
  · intro q
    refine ⟨fun i ↦ ψ i (loopClass q), ?_⟩
    have he : f q = ∑ i, (ψ i (loopClass q) : ℚ) • f (p i) := by
      apply d.ext
      intro j
      simp [f, hd, hv, hψ, -Fintype.sum_sum_type]
    intro u
    have he' := LinearMap.congr_fun he ((Cell.singleB s ℚ 1 X).symm u)
    simpa [f] using he'

end SectionConjecture.LogBound.PlaneAnchor.Integral
