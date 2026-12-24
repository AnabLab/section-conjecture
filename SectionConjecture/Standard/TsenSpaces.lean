import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Ported.WeilCurves.FunctionField.Riemann
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Riemann–Roch bounds for Tsen's theorem

Restricting the variables to a space of functions with bounded poles gives
more scalar variables than scalar equations for a homogeneous polynomial of
degree smaller than the number of variables.
-/

noncomputable section

open scoped BigOperators

namespace SectionConjecture.Standard

open WeilCurves.FunctionField

section Evaluation

variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
  [PerfectField k] [IsFunctionField k E]

open WeilCurves.FunctionField.Divisor

private theorem mul_mem_L_add {A B : WeilCurves.FunctionField.Divisor k E} {x y : E}
    (hx : x ∈ L A) (hy : y ∈ L B) :
    x * y ∈ L (A + B) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  refine mem_L.mpr (Or.inr fun P => ?_)
  rw [P.ord_mul hx0 hy0]
  have hx' := ((mem_L.mp hx).resolve_left hx0) P
  have hy' := ((mem_L.mp hy).resolve_left hy0) P
  simp only [Finsupp.coe_add, Pi.add_apply]
  omega

private theorem one_mem_L_zero : (1 : E) ∈ L (0 : WeilCurves.FunctionField.Divisor k E) := by
  apply mem_L.mpr
  exact Or.inr fun P => by simp

private theorem pow_mem_L_nsmul {A : WeilCurves.FunctionField.Divisor k E} {x : E} (hx : x ∈ L A) (d : ℕ) :
    x ^ d ∈ L (d • A) := by
  induction d with
  | zero => simpa only [pow_zero, zero_nsmul] using (one_mem_L_zero (k := k) (E := E))
  | succ d hd =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_L_add hd hx

private theorem prod_powers_mem_L {D : WeilCurves.FunctionField.Divisor k E} (x : ι → E) (hx : ∀ i, x i ∈ L D)
    (a : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, x i ^ a i) ∈ L ((∑ i ∈ s, a i) • D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty, zero_nsmul] using
      (one_mem_L_zero (k := k) (E := E))
  | insert i s hi hs =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_nsmul]
    exact mul_mem_L_add (pow_mem_L_nsmul (hx i) (a i)) hs

end Evaluation

open WeilCurves.FunctionField.Divisor

/-- Riemann–Roch bounds on inputs and outputs of a homogeneous polynomial.
When the degree is smaller than the number of variables, the input dimension
exceeds the output dimension. -/
theorem exists_tsen_spaces {k E ι : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (hE : IsCurveFunctionField k E) [Fintype ι] {n : ℕ} (f : MvPolynomial ι E)
    (hf : f.IsHomogeneous n) (hn : n < Fintype.card ι) :
    ∃ U V : Submodule k E, FiniteDimensional k U ∧ FiniteDimensional k V ∧
      Module.finrank k V < Fintype.card ι * Module.finrank k U ∧
      ∀ x : ι → E, (∀ i, x i ∈ U) → MvPolynomial.eval x f ∈ V := by
  classical
  let : IsFunctionField k E := hE.isFunctionField
  let A : WeilCurves.FunctionField.Divisor k E := ∑ a ∈ f.support, polarDivisor k (f.coeff a)
  have hA : 0 ≤ A := Finset.sum_nonneg fun a _ => polarDivisor_nonneg (f.coeff a)
  let c : ℤ := riemannConst k E
  let b : ℤ := A.deg + ell (0 : WeilCurves.FunctionField.Divisor k E) + Fintype.card ι * c
  let t : ℤ := |b| + 1
  let P : WeilCurves.FunctionField.Place k E := Classical.arbitrary _
  let D : WeilCurves.FunctionField.Divisor k E := Finsupp.single P t
  have ht : 0 ≤ t := add_nonneg (abs_nonneg _) zero_le_one
  have hP : (1 : ℤ) ≤ P.deg := by exact_mod_cast P.deg_pos
  have htD : t ≤ D.deg := by
    simpa only [D, deg_single, mul_one] using mul_le_mul_of_nonneg_left hP ht
  have hD : 0 ≤ D.deg := ht.trans htD
  have hbD : b < D.deg := by
    have := le_abs_self b
    omega
  have hn' : (n : ℤ) + 1 ≤ Fintype.card ι := by exact_mod_cast Nat.succ_le_of_lt hn
  have hmul := mul_le_mul_of_nonneg_right hn' hD
  have hlow : (Fintype.card ι : ℤ) * (D.deg - c) ≤ Fintype.card ι * (ell D : ℤ) :=
    mul_le_mul_of_nonneg_left (riemann_inequality D) (Int.natCast_nonneg _)
  have hnonneg : 0 ≤ (n : ℤ) * D.deg + A.deg + ell (0 : WeilCurves.FunctionField.Divisor k E) :=
    add_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) hD) (deg_nonneg hA))
      (Int.natCast_nonneg _)
  have hupp : (ell (n • D + A) : ℤ) ≤ n * D.deg + A.deg + ell (0 : WeilCurves.FunctionField.Divisor k E) := by
    simpa only [deg_add, deg_nsmul, max_eq_right hnonneg] using ell_le_max (n • D + A)
  have hdim : (ell (n • D + A) : ℤ) < Fintype.card ι * (ell D : ℤ) := by
    dsimp only [b] at hbD
    linarith only [hmul, hlow, hupp, hbD]
  refine ⟨L D, L (n • D + A), inferInstance, inferInstance, ?_, ?_⟩
  · change ell (n • D + A) < Fintype.card ι * ell D
    exact_mod_cast hdim
  · intro x hx
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have hcoeff : f.coeff a ∈ L A := by
      apply L_mono (Finset.single_le_sum (f := fun b => polarDivisor k (f.coeff b))
        (fun b _ => polarDivisor_nonneg (f.coeff b)) ha)
      simpa only [pow_one, one_nsmul] using pow_mem_L (k := k) (f.coeff a) 1
    have hpow := prod_powers_mem_L x hx a a.support
    rw [← hf.degree_eq_sum_deg_support ha] at hpow
    rw [MvPolynomial.eval_monomial, Finsupp.prod, mul_comm]
    exact mul_mem_L_add hpow hcoeff

end SectionConjecture.Standard
