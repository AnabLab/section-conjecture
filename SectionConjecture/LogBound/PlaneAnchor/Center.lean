import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
import Mathlib.Analysis.Complex.AbsMax

/-!
# Controlling the period quotient at the centre of the transverse disc

Apply maximum modulus to each entry of the untwisted period and its inverse.
The quotient needs a constant Betti splitting and a regular de Rham splitting.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Face
open Matrix Metric
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {X T n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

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
  obtain ⟨k,hk⟩ := b i j
  refine ⟨k,fun x => Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 1)) (h x i j) ?_
      (subset_closure (mem_ball_self (by norm_num : (0:ℝ) < 1)))⟩
  intro w hw
  obtain ⟨t,rfl⟩ := cover w hw
  exact hk (x,t)

theorem quotient (g : Growth X) (z : T → ℂ)
    (cover : ∀ w ∈ frontier (ball (0:ℂ) 1), ∃ t, z t = w)
    (U : X → ℂ → GL n ℂ)
    (h : ∀ x i j, DiffContOnCl ℂ (fun w => (U x w).val i j) (ball (0:ℂ) 1))
    (k : ∀ x i j, DiffContOnCl ℂ (fun w => ((U x w)⁻¹).val i j) (ball (0:ℂ) 1))
    (b : (liftBound g).Pair fun t : X × T => U t.1 (z t.2))
    (P : X → GL m ℂ) (q : Matrix m n ℂ) (i : Matrix n m ℂ)
    (qi : q * i = 1)
    (d : X → Matrix m n ℂ) (e : X → Matrix n m ℂ)
    (bd : g.Mat d) (be : g.Mat e) (de : ∀ x, d x * e x = 1)
    (eq : ∀ x, q * (U x 0).val = (P x).val * d x) : g.Pair P := by
  have u := center g z cover (fun x w => (U x w).val) h b.1
  have v := center g z cover (fun x w => ((U x w)⁻¹).val) k b.2
  constructor
  · refine (((g.mat_const q).mul u).mul be).congr fun x => ?_
    rw [eq, Matrix.mul_assoc, de, Matrix.mul_one]
  · refine ((bd.mul v).mul (g.mat_const i)).congr fun x => ?_
    have aux : (P x).val * (d x * (U x 0).inv * i) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← eq, Matrix.mul_assoc q,
        (U x 0).val_inv, Matrix.mul_one, qi]
    exact (Matrix.one_mul _).symm.trans (by
      rw [← (P x).inv_val, Matrix.mul_assoc]
      change (P x).inv * ((P x).val * (d x * (U x 0).inv * i)) = _
      rw [aux, Matrix.mul_one]
      rfl)

end SectionConjecture.LogBound.PlaneAnchor.Face
