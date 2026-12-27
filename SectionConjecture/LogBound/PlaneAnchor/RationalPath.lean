import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
import Mathlib.Topology.Separation.Lemmas

/-!
# Rational quotients along a face path

This proves the transport law for rectangular rational quotient matrices, including the two
endpoint corrections, in C2 step 14 of the plan on issue #2721 (issue #3517).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Matrix
open scoped unitInterval Kronecker Matrix.Norms.Elementwise

namespace RationalPath

/-- Scalar extension commutes with the Kronecker product with an identity matrix. -/
private theorem map_kronecker_one {n : Type} [DecidableEq n]
    (A : Matrix n n ℚ) :
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).map (algebraMap ℚ ℂ) =
      A.map (algebraMap ℚ ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)).map (algebraMap ℚ ℂ) =
      A.map (algebraMap ℚ ℂ) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
  simpa only [Matrix.map_one, map_zero, map_one] using h

/-- A continuous complex-valued function with rational values is constant on a connected space. -/
private theorem rational_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X → ℚ) (hf : Continuous fun x ↦ algebraMap ℚ ℂ (f x)) (x y : X) :
    f x = f y := by
  apply (algebraMap ℚ ℂ).injective
  exact (Set.countable_range (algebraMap ℚ ℂ)).isTotallyDisconnected _
    (by rintro _ ⟨z, rfl⟩; exact ⟨f z, rfl⟩) (isPreconnected_range hf)
    ⟨x, rfl⟩ ⟨y, rfl⟩

end RationalPath

/-- Read the rational quotient in one continuous strip frame along a face
path. The rational matrices need no continuity and the corrections may
depend on the position along the path, even at a repeated point. -/
theorem rational_path {D : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (Y : Panel 2 D n) (hY : Continuous Y.P)
    {s t : D.Mark} (p : Path (D.loc s) (D.loc t))
    (H : D.Pt → Matrix n (n × Fin 2) ℂ) (hH : Continuous H)
    (R : I → GL n ℂ) (hR : Continuous fun i => (R i).val)
    (V₀ : GL (Fin 2) ℂ) (Q : D.Mark → Matrix n (n × Fin 2) ℚ)
    (B : ∀ i : I, ∀ m : D.Mark, D.loc m = p i → GL n ℚ)
    (hm : ∀ i m (e : D.loc m = p i),
      (Y.P m).val * H (p i) = (Q m).map (algebraMap ℚ ℂ) *
        (((B i m e).val.map (algebraMap ℚ ℂ) * (R i).val) ⊗ₖ V₀.invᵀ)) :
    (Y.betti s t ⟦p⟧).val * Q s =
      Q t * ((B 1 t p.target.symm * (B 0 s p.source.symm)⁻¹).val ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  let l := D.covering.liftPath p s p.source
  have e (i : I) : D.loc (l i) = p i :=
    congrFun (D.covering.liftPath_lifts p s p.source) i
  have hl0 : l 0 = s := D.covering.liftPath_zero p s p.source
  let S (i : I) := (R i).val ⊗ₖ V₀.invᵀ
  let T (i : I) := (R i).inv ⊗ₖ V₀.valᵀ
  have hST (i : I) : S i * T i = 1 := by
    dsimp only [S, T]
    rw [← Matrix.mul_kronecker_mul, (R i).val_inv, ← Matrix.transpose_mul,
      V₀.val_inv, Matrix.transpose_one, Matrix.one_kronecker_one]
  have hnormalize (i : I) (m : D.Mark) (d : D.loc m = p i) :
      (Q m * ((B i m d).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))).map
        (algebraMap ℚ ℂ) = (Y.P m).val * H (p i) * T i := by
    have hfactor : (Y.P m).val * H (p i) =
        (Q m * ((B i m d).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))).map
          (algebraMap ℚ ℂ) * S i := by
      rw [Matrix.map_mul, RationalPath.map_kronecker_one, Matrix.mul_assoc]
      dsimp only [S]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      exact hm i m d
    rw [hfactor, Matrix.mul_assoc, hST, Matrix.mul_one]
  let F (i : I) := Q (l i) * ((B i (l i) (e i)).val ⊗ₖ
    (1 : Matrix (Fin 2) (Fin 2) ℚ))
  have hF (i : I) : (F i).map (algebraMap ℚ ℂ) =
      (Y.P (l i)).val * H (p i) * T i := hnormalize i (l i) (e i)
  have hRi : Continuous fun i ↦ (R i).inv := by
    have hinv : Continuous fun i ↦ (R i).val⁻¹ := by
      apply continuous_iff_continuousAt.mpr
      intro i
      apply (continuousAt_matrix_inv (R i).val ?_).comp
        (f := fun j : I ↦ (R j).val) hR.continuousAt
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (R i).det_ne_zero
    change Continuous fun i ↦ ((R i)⁻¹).val
    simpa only [GeneralLinearGroup.coe_inv] using hinv
  have hT : Continuous T := by
    apply continuous_matrix
    intro a b
    exact (hRi.matrix_elem a.1 b.1).mul continuous_const
  have hFc : Continuous fun i ↦ (F i).map (algebraMap ℚ ℂ) := by
    simp_rw [hF]
    exact ((Units.continuous_val.comp (hY.comp l.continuous)).matrix_mul
      (hH.comp p.continuous)).matrix_mul hT
  have hconst : F 0 = F 1 := by
    ext a b
    exact RationalPath.rational_eq (fun i ↦ F i a b) (hFc.matrix_elem a b) 0 1
  have hb : Y.betti s t ⟦p⟧ = Y.shift (l 1) t ((e 1).trans p.target) := rfl
  have hP : (Y.P t).val = (Y.betti s t ⟦p⟧).val.map (algebraMap ℚ ℂ) *
      (Y.P (l 1)).val := by
    rw [hb]
    exact congrArg Units.val (Y.P_eq (l 1) t ((e 1).trans p.target))
  have hend : (Y.betti s t ⟦p⟧).val * F 1 =
      Q t * ((B 1 t p.target.symm).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [hb] at hP ⊢
    apply Matrix.map_injective (algebraMap ℚ ℂ).injective
    dsimp only
    rw [Matrix.map_mul, hF 1, hnormalize 1 t p.target.symm, hP]
    simp only [Matrix.mul_assoc]
  have hstart : F 0 =
      Q s * ((B 0 s p.source.symm).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
    dsimp only [F]
    simp only [hl0]
  have heq : (Y.betti s t ⟦p⟧).val *
      (Q s * ((B 0 s p.source.symm).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ))) =
      Q t * ((B 1 t p.target.symm).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [← hstart, hconst]
    exact hend
  calc
    (Y.betti s t ⟦p⟧).val * Q s =
        ((Y.betti s t ⟦p⟧).val *
          (Q s * ((B 0 s p.source.symm).val ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)))) *
          ((B 0 s p.source.symm).inv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        (B 0 s p.source.symm).val_inv, Matrix.one_mul, Matrix.one_kronecker_one,
        Matrix.mul_one]
    _ = (Q t * ((B 1 t p.target.symm).val ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℚ))) *
        ((B 0 s p.source.symm).inv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by rw [heq]
    _ = Q t * ((B 1 t p.target.symm * (B 0 s p.source.symm)⁻¹).val ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      rfl

end SectionConjecture.LogBound.PlaneAnchor.Transport
