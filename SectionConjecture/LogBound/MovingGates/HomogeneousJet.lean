import SectionConjecture.LogBound.MovingGates.JetLimit

/-!
# The full jet of the integrated digit series

Trperiod 800–848. Factor a time variable out of each digit
coordinate before forming homogeneous terms. Passing to the
limit in their Taylor coefficients uses a uniform bound at the
selected place, supplied by the p-free denominator estimate.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds Filter Finset
open scoped Topology

namespace Jet.Constant

variable {K : Type} [NormedField K] {θ : qbar} {φ : qbar →+* K}
  {R : ℕ} {I : Type} {s : Finset I} {f : I → PowerSeries qbar} {y : I → K}

theorem sum (h : ∀ i ∈ s, Jet.Constant θ φ R (f i) (y i)) :
    Jet.Constant θ φ R (∑ i ∈ s, f i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (C (R := R) (φ := φ) (θ := θ) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (h : ∀ i ∈ s, Jet.Constant θ φ R (f i) (y i)) :
    Jet.Constant θ φ R (∏ i ∈ s, f i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (C (R := R) (φ := φ) (θ := θ) 1)
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Jet.Constant

variable {ι κ : Type} [Fintype ι] (u : (j : ℕ) → (Fin j → ι) → qbar)
  (d : κ → qbar) (r : ι → ℕ → κ) {p : Nat.Primes} (c : ℕ)

/-- Set to zero all homogeneous terms above the cutoff. -/
private def cut (n j : ℕ) (w : Fin j → ι) := if j ≤ n then u j w else 0

private theorem cut_eq (n : ℕ) :
    integrated u d r p c n = series p c (grouped (cut u n) d r) := by
  apply PowerSeries.ext
  intro m
  rw [coeff_series (cut u n) d r p c (le_max_left m n)]
  apply congrArg (PowerSeries.coeff m)
  unfold integrated
  rw [← sum_subset (Icc_subset_Icc (le_refl 1) (le_max_right m n) :
      Icc 1 n ⊆ Icc 1 (max m n)) (f := fun j => PowerSeries.C
        ((p.val : qbar) ^ ((c + 1) * j) / j) *
          (PowerSeries.X ^ j * component (cut u n) d r j))]
  · refine sum_congr rfl fun j hj => ?_
    simp [component, cut, (mem_Icc.mp hj).2]
  · intro j hj hj'
    have h : ¬ j ≤ n := fun h => hj' (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, h⟩)
    simp [component, cut, h]

/-- Even coefficients beyond the time truncation are uniformly bounded. -/
theorem clears_cut (p : Nat.Primes) (n : ℕ) (hu : ∀ j w, IsIntegral ℤ (u j w))
    (hd : ∀ i, IsIntegral ℤ (d i)) :
    Clears p 1 (integrated u d r p c n) := by
  rw [cut_eq]
  refine clears_integrated _ _ _ _ _ ?_ hd
  intro j w
  unfold cut
  split
  · exact hu j w
  · exact isIntegral_zero

variable {K : Type} [NormedField K] {θ : qbar} {φ : qbar →+* K}
  {R : ℕ} {y : ι → K}

/-- At the assigned coordinate values each homogeneous numerator is
a finite sum of products. -/
def homogeneous (φ : qbar →+* K) (y : ι → K) (j : ℕ) :=
  ∑ w : Fin j → ι, φ (u j w) * ∏ i, y (w i)

theorem component_jet (h : ∀ i, Jet.Constant θ φ R
    (PowerSeries.X * PowerSeries.mk (fun l => d (r i l))) (y i)) (j : ℕ) :
    Jet.Constant θ φ R (PowerSeries.X ^ j * component u d r j)
      (homogeneous u φ y j) := by
  rw [component, mul_sum, homogeneous]
  refine Jet.Constant.sum fun w _ => ?_
  rw [mul_left_comm]
  refine Jet.Constant.mul (Jet.Constant.C _) ?_
  have hprod := Jet.Constant.prod (s := univ) (fun i _ => h (w i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
  exact hprod

/-- The point value of the radial expansion through degree n. -/
def radialValue (p : Nat.Primes) (φ : qbar →+* K) (y : ι → K) (n : ℕ) :=
  ∑ j ∈ Icc 1 n, φ ((p.val : qbar) ^ ((c + 1) * j) / j) * homogeneous u φ y j

/-- Integration preserves the prescribed constant jet. -/
theorem integrated_jet {v : Emb qbar} (hv : v.base = some p) (ht : v.abv θ < 1)
    (hu : ∀ j w, IsIntegral ℤ (u j w)) (hd : ∀ i, IsIntegral ℤ (d i))
    {y : ι → completedAt v.base} {z : completedAt v.base}
    (h : ∀ i, Jet.Constant θ v.cHom R (PowerSeries.X * PowerSeries.mk
      (fun l => d (r i l))) (y i))
    (hz : Tendsto (radialValue u c p v.cHom y) atTop (𝓝 z)) :
    Jet.Constant θ v.cHom R (series p c (grouped u d r)) z := by
  refine Jet.Constant.limit (f := integrated u d r p c) (by simp [hv]) ht ?_ ?_ ?_ hz
  · intro n
    exact Jet.Constant.sum fun j _ =>
      (Jet.Constant.C _).mul (component_jet u d r h j)
  · intro n i
    have ha := (Emb.isIntegral_iff _).mp (clears_cut u d r c p n hu hd i) v (by simp [hv])
    rwa [map_mul, map_pow, Jet.multiplier_unit hv, one_pow, one_mul] at ha
  · exact fun i n hi => (coeff_series u d r p c hi).symm

end
end SectionConjecture.LogBound.MovingGates.Radial
