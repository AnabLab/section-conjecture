import SectionConjecture.LogBound.OrderedBounds.Norm
import SectionConjecture.LogBound.ValuedAction.Builders

/-!
# From scaled step costs to a bounded gate

Theorem 19.1 (`thm:pair5`), part (2). Reserve an arbitrary
factor for the terminal modes. A bound on scaled log costs
suffices in both directions.
-/

namespace SectionConjecture.LogBound.OrderedBounds

noncomputable section
open Matrix TorusCovariance
open OAI.NumberTheory.Transcendence PadicSchanuel LocalWeights
open UltrametricAbsoluteValue
open scoped Classical Kronecker


open Schanuel Schanuel.Presentation Filter
open scoped ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R : Reg ι} {z : ι → ℝ}

/-- Boundedness in cloud units only. There is no uniformity
condition across selected scales. -/
def Fits (W : ValuedEnvironment ι) (z : ι → ℝ) : Prop :=
  ∃ c : ℝ, ∀ᶠ i in W.U, W.t i * z i ≤ c

/-- Append the identity without changing the active matrix. -/
def extend (S : Reg ι) (A : ∀ i, GL (R i) ℂ) (i : ι) :
    GL (R.prod S i) ℂ where
  val := (A i).val ⊗ₖ (1 : Matrix (S i) (S i) ℂ)
  inv := (A i).inv ⊗ₖ (1 : Matrix (S i) (S i) ℂ)
  val_inv := by rw [← mul_kronecker_mul, (A i).val_inv, one_mul, one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul, (A i).inv_val, one_mul, one_kronecker_one]

/-- Realize the ordered family by a bounded unit at this place.
The scaled bound is needed only on a large set of indices. -/
def install (S : Reg ι) (A : ∀ i, GL (R i) ℂ)
    (h : ∀ i, Bound (A i) (z i)) (hf : Fits W z) :
    ValuedAction.Gate W (R.prod S) where
  matrix := extend S A
  bounds := by
    obtain ⟨c, hc⟩ := hf
    have he : ∀ᶠ i in W.U, Real.exp (z i) ≤ Real.exp (c / W.t i) := by
      filter_upwards [hc] with i hi
      exact Real.exp_le_exp.mpr ((le_div_iff₀' (W.t_pos i)).mpr hi)
    refine ⟨c, ?_, ?_⟩
    · filter_upwards [he] with i hi
      exact (((h i).1.mono hi).kronecker_one (Z := S i)).2
    · filter_upwards [he] with i hi
      exact (((h i).2.mono hi).kronecker_one (Z := S i)).2

end
end SectionConjecture.LogBound.OrderedBounds
