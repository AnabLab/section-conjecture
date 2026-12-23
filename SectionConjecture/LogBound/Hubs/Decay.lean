import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import SectionConjecture.LogBound.Hubs.Series

/-!
# Exponential decay of Laurent coefficients

Lemma 23.4 (`thm:actual`). The entrywise bound is stated in
multiplicative form to include zero coefficients. It gives a
convergent Laurent expansion on the unit torus.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid IsUltrametricDist MvPolynomial

variable {p b : ℕ} [Fact p.Prime]

namespace Laurent

variable {ι D X : Type} {B : ℝ}

/-- The sum of the absolute values of the components. -/
def order (i : Fin b → ℤ) : ℕ := ∑ j, (i j).natAbs

private theorem outside (N : ℕ) :
    ∃ s : Finset (Fin b → ℤ), ∀ i, i ∉ s → N < order i := by
  classical
  have h := Set.Finite.pi fun _j : Fin b => Set.finite_Icc (-(N : ℤ)) (N : ℤ)
  refine ⟨h.toFinset, fun i hni => lt_of_not_ge fun hi => hni ?_⟩
  apply h.mem_toFinset.mpr
  intro j _
  have hj : (i j).natAbs ≤ N :=
    (Finset.single_le_sum (f := fun k => (i k).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hi
  change -(N : ℤ) ≤ i j ∧ i j ≤ (N : ℤ)
  omega

/-- Entrywise version of the coefficient hypothesis in (23.7). -/
def Decays (M : (Fin b → ℤ) → Matrix D X ℂ_[p]) (A c : ℝ) : Prop :=
  ∀ i, EntrywiseNormBound (M i) (Real.exp (A - c * order i))

variable {M : (Fin b → ℤ) → Matrix D X ℂ_[p]} {A c : ℝ}

/-- Arbitrarily small coefficients off a finite box. -/
theorem Decays.tail (h : Decays M A c) (hc : 0 < c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset (Fin b → ℤ), ∀ i, i ∉ s → EntrywiseNormBound (M i) δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((A - Real.log δ) / c)
  obtain ⟨s, hs⟩ := outside (b := b) N
  refine ⟨s, fun i hi => (h i).mono ?_⟩
  rw [← Real.le_log_iff_exp_le hδ]
  have hn : (N : ℝ) ≤ order i := Nat.cast_le.mpr (hs i hi).le
  have ht := (div_lt_iff₀ hc).mp (hN.trans_le hn)
  linarith only [ht]

/-- Evaluate a coefficient array with any exponent substitution.
On the ordinary unit torus there is no denominator loss. -/
def series (e : ι → Fin b → ℤ) (M : ι → Matrix D X ℂ_[p])
    (z : Torus p b) : Matrix D X ℂ_[p] :=
  Matrix.of fun j k => ∑' i, M i j k * character (e i) z

/-- A decaying coefficient array defines a convergent expansion.
Changing exponents, even noninjectively, preserves the estimates. -/
theorem Decays.expansion (h : Decays M A c) (hc : 0 < c)
    {a : ℕ} (e : (Fin b → ℤ) → Fin a → ℤ) :
    Expansion e M (series e M) (Real.exp A) := by
  refine ⟨(Real.exp_pos _).le, fun i => (h i).mono
    (Real.exp_le_exp.mpr (sub_le_self _ (by positivity))), h.tail hc, ?_⟩
  intro x j k
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (f := fun i => M i j k * character (e i) x) ?_).hasSum
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨s, hs⟩ := h.tail hc (δ / 2) (half_pos hδ)
  filter_upwards [s.eventually_cofinite_notMem] with i hi
  rw [dist_zero_right, norm_mul, norm_character, mul_one]
  exact ((hs i hi).2 j k).trans_lt (half_lt_self hδ)

end Laurent

end
end SectionConjecture.LogBound.Hubs
