import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral coefficients from interpolation in the special fibre

For the cyclic cover in §5 of *The p-adic section conjecture*, the fixed
evaluations in the special fibre determine powers of values of a polynomial
of bounded degree. Interpolation shows that the coefficients are integral
over the field of constants, even when the residue characteristic divides
the exponent.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {L : Type*} [Field L] {ι : Type*}

/-- Interpolate over the integral closure. It suffices that the nodes and the
inverses of their pairwise differences are integral over the base ring. -/
theorem isIntegral_coeff_of_eval_pow_of_integral_differences
    {R : Type*} [CommRing R] [Algebra R L] {p : L[X]} {S : Finset ι} {v : ι → L}
    {q : ℕ} (hq : q ≠ 0) (hp : p.natDegree < S.card)
    (hv : Set.InjOn v S) (hnode : ∀ i ∈ S, IsIntegral R (v i))
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsIntegral R (v i - v j)⁻¹)
    (heval : ∀ i ∈ S, IsIntegral R ((p.eval (v i)) ^ q)) :
    ∀ n : ℕ, IsIntegral R (p.coeff n) := by
  classical
  let φ : integralClosure R L →+* L := (integralClosure R L).val.toRingHom
  have hC {x : L} (hx : IsIntegral R x) : C x ∈ liftsRing φ := by
    apply (lifts_iff_liftsRing φ _).mp
    exact C'_mem_lifts ⟨⟨x, (mem_integralClosure_iff R L).mpr hx⟩, rfl⟩
  have hX : (X : L[X]) ∈ liftsRing φ :=
    (lifts_iff_liftsRing φ _).mp (X_mem_lifts φ)
  have hdeg : p.degree < (S.card : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hp)
  have hpoly : p ∈ liftsRing φ := by
    rw [Lagrange.eq_interpolate hv hdeg, Lagrange.interpolate_apply]
    apply sum_mem
    intro i hi
    refine mul_mem (hC (IsIntegral.of_pow (Nat.pos_of_ne_zero hq) (heval i hi))) ?_
    rw [Lagrange.basis]
    apply prod_mem
    intro j hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    rw [Lagrange.basisDivisor]
    exact mul_mem (hC (hdiff i hi j hjS hji.symm)) (sub_mem hX (hC (hnode j hjS)))
  intro n
  have hlift : p ∈ lifts φ := (lifts_iff_liftsRing φ p).mpr hpoly
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts p).mp hlift n
  rw [← hx]
  exact (mem_integralClosure_iff R L).mp x.property

variable {k : Type*} [Field k] [Algebra k L]

/-- Over a field, all inverses of differences of integral nodes are integral. -/
theorem isIntegral_coeff_of_eval_pow_at_integral_nodes
    {p : L[X]} {S : Finset ι} {v : ι → L} {q : ℕ} (hq : q ≠ 0)
    (hp : p.natDegree < S.card) (hv : Set.InjOn v S)
    (hnode : ∀ i ∈ S, IsIntegral k (v i))
    (heval : ∀ i ∈ S, IsIntegral k ((p.eval (v i)) ^ q)) :
    ∀ n : ℕ, IsIntegral k (p.coeff n) :=
  isIntegral_coeff_of_eval_pow_of_integral_differences hq hp hv hnode
    (fun i hi j hj _ ↦ ((hnode i hi).sub (hnode j hj)).inv) heval

/-- If a polynomial of degree at most d takes values whose q-th powers
are integral at d+1 distinct points of the base field, each coefficient
is integral over that field. -/
theorem isIntegral_coeff_of_eval_pow {p : L[X]} {S : Finset k} {d q : ℕ}
    (hp : p.natDegree ≤ d) (hS : S.card = d + 1) (hq : q ≠ 0)
    (heval : ∀ s ∈ S, IsIntegral k ((p.eval (algebraMap k L s)) ^ q)) :
    ∀ n : ℕ, IsIntegral k (p.coeff n) := by
  have hdeg : p.natDegree < S.card := by
    rw [hS]
    exact Nat.lt_succ_of_le hp
  exact isIntegral_coeff_of_eval_pow_at_integral_nodes hq hdeg
    (algebraMap k L).injective.injOn (fun _ _ ↦ isIntegral_algebraMap) heval

end SectionConjecture.Phase2.OuterNorm
