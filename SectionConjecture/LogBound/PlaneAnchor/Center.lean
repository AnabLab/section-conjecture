import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import Mathlib.Analysis.Complex.AbsMax

/-!
# Controlling the period quotient at the centre of the transverse disc

Apply maximum modulus to each entry of the untwisted period and its inverse.
A regular de Rham splitting supplies a constant Betti splitting at one mark.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open Matrix Metric
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {X T n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Use the growth base of the original test at every contour position. -/
def liftBound (g : Growth X) : Growth (X × T) :=
  ⟨fun t => g.base t.1, fun t => g.two t.1⟩

omit [Fintype n] [DecidableEq n] in
theorem center (g : Growth X) (z : T → ℂ)
    (cover : ∀ w ∈ frontier (ball (0:ℂ) 1), ∃ t, z t = w)
    (A : X → ℂ → Matrix n n ℂ)
    (h : ∀ x i j, DiffContOnCl ℂ (fun w => A x w i j) (ball (0:ℂ) 1))
    (b : (liftBound g).Mat fun t : X × T => A t.1 (z t.2)) :
    g.Mat (fun x => A x 0) := by
  intro i j
  obtain ⟨k, hk⟩ := b i j
  refine ⟨k, fun x => Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 1)) (h x i j) ?_
      (subset_closure (mem_ball_self (by norm_num : (0:ℝ) < 1)))⟩
  intro w hw
  obtain ⟨t, rfl⟩ := cover w hw
  exact hk (x, t)

/-- A quotient with a constant Betti projection and a split regular
de Rham projection inherits moderate growth. -/
theorem moderate_quotient {S : OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Hall}
    {U : S.Mark → GL n ℂ} (hU : Moderate U) (Y : S.Mark → GL m ℂ)
    (q : Matrix m n ℂ) (d : Matrix m n S.A) (e : Matrix n m S.A) (de : d * e = 1)
    (eq : ∀ s, q * (U s).val = (Y s).val * d.map (S.eval s)) :
    Moderate Y := by
  have split (s) : d.map (S.eval s) * e.map (S.eval s) = 1 := by
    rw [← Matrix.map_mul, de, Matrix.map_one _ (map_zero _) (map_one _)]
  let i := (U S.zero).val * e.map (S.eval S.zero) * (Y S.zero).inv
  have qi : q * i = 1 := by
    unfold i
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, eq, Matrix.mul_assoc _ (d.map _), split,
      Matrix.mul_one, (Y S.zero).val_inv]
  intro X _ _ _ x hx ha g hg
  obtain ⟨u, v⟩ := hU x hx ha g hg
  constructor
  · refine (((g.mat_const q).mul u).mul (hg.mat e)).congr fun t => ?_
    simp only [Function.comp_apply, eq, Matrix.mul_assoc, split, Matrix.mul_one]
  · refine (((hg.mat d).mul v).mul (g.mat_const i)).congr fun t => ?_
    change d.map (S.eval (x t)) * (U (x t)).inv * i = (Y (x t)).inv
    have aux : (Y (x t)).val * (d.map (S.eval (x t)) * (U (x t)).inv * i) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc _ (d.map _), ← eq, Matrix.mul_assoc q,
        (U (x t)).val_inv, Matrix.mul_one, qi]
    conv_lhs => rw [← Matrix.one_mul (d.map _ * _ * _), ← (Y (x t)).inv_val,
      Matrix.mul_assoc, aux, Matrix.mul_one]

end SectionConjecture.LogBound.PlaneAnchor.Face
