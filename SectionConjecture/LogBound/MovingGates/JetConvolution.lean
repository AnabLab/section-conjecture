import SectionConjecture.LogBound.MovingGates.JetDivision
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Taylor jets of Cauchy products at the selected place

Trperiod 808–848 and 900–912. The jet of an arc coordinate is
constant at the selected place. Its products require two finite
convolutions, in the series degree and the displaced degree.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Jet

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

variable {K : Type} [NormedField K]

/-- Absolute convergence with a specified sum. -/
def Sums (f : ℕ → K) (a : K) : Prop :=
  HasSum f a ∧ Summable (fun i => ‖f i‖)

namespace Sums

variable {f g : ℕ → K} {a b : K}

theorem add (hf : Sums f a) (hg : Sums g b) :
    Sums (fun n => f n + g n) (a + b) :=
  ⟨hf.1.add hg.1, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le ..) (hf.2.add hg.2)⟩

theorem sum {I : Type} {s : Finset I} {f : I → ℕ → K} {a : I → K}
    (hf : ∀ i ∈ s, Sums (f i) (a i)) :
    Sums (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨hasSum_zero, by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem mul (hf : Sums f a) (hg : Sums g b) :
    Sums (fun n => ∑ z ∈ antidiagonal n, f z.1 * g z.2) (a * b) := by
  simp_rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => f x * g y)]
  rw [← hf.1.tsum_eq, ← hg.1.tsum_eq]
  exact ⟨hasSum_sum_range_mul_of_summable_norm' hf.2 hf.1.summable hg.2 hg.1.summable,
    summable_norm_sum_mul_range_of_summable_norm hf.2 hg.2⟩

end Sums

variable (θ : qbar) (φ : qbar →+* K) (f g : PowerSeries qbar)

/-- The Taylor coefficients of a monomial multiply by convolution. -/
theorem term_add (i k j : ℕ) :
    term θ (i + k) j = ∑ z ∈ antidiagonal j, term θ i z.1 * term θ k z.2 := by
  have h (n m : ℕ) : term θ n m =
      ((Polynomial.X + Polynomial.C θ) ^ n).coeff m := by
    rw [term, Polynomial.coeff_X_add_C_pow, mul_comm]
  simp_rw [h]
  rw [pow_add, Polynomial.coeff_mul]

/-- Contribution of degree n to the j-th Taylor coefficient. -/
def piece (j n : ℕ) := φ (term θ n j * PowerSeries.coeff n f)

/-- Interchange the series and Taylor convolutions. -/
theorem piece_mul (j n : ℕ) :
    piece θ φ (f * g) j n =
      ∑ z ∈ antidiagonal j, ∑ u ∈ antidiagonal n,
        piece θ φ f z.1 u.1 * piece θ φ g z.2 u.2 := by
  rw [piece, PowerSeries.coeff_mul, mul_sum, map_sum, sum_comm (s := antidiagonal j)]
  refine sum_congr rfl fun u hu => ?_
  have hn := HasAntidiagonal.mem_antidiagonal.mp hu
  rw [← hn, term_add, sum_mul, map_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [piece, piece, ← map_mul, mul_mul_mul_comm]

end
end SectionConjecture.LogBound.MovingGates.Radial.Jet
