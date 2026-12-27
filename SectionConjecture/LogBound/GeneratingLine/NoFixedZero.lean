import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Ring
import SectionConjecture.LogBound.GeneratingLine.Pullback

/-! Every point away from zero and one can be avoided. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

/-- The numerator variables in the homogenization of `g` when the denominator
has a fixed value `z`. At zero only the top homogeneous component survives. -/
private def slice (g : MvPolynomial ι ℂ) (z : ℂ) : MvPolynomial ι ℂ :=
  ∑ d ∈ g.support, MvPolynomial.monomial d
    (g.coeff d * z ^ (g.totalDegree - d.sum (fun _ e => e)))

omit [Fintype ι] in
private lemma slice_ne_zero {g : MvPolynomial ι ℂ} (hg : g ≠ 0) (z : ℂ) :
    slice g z ≠ 0 := by
  classical
  obtain ⟨d, hd, he⟩ := g.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hg)
    (fun d => d.sum (fun _ e => e))
  have ht : g.totalDegree = d.sum (fun _ e => e) := he
  have hc : (slice g z).coeff d = g.coeff d := by
    rw [slice, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem d hd]
    · simp only [MvPolynomial.coeff_monomial, ite_true, ht, Nat.sub_self, pow_zero, mul_one]
    · intro e _ hed
      rw [MvPolynomial.coeff_monomial, ite_eq_right hed]
  intro h
  rw [h, AddMonoidAlgebra.coeff_zero] at hc
  exact MvPolynomial.mem_support_iff.mp hd hc.symm

variable (P : Formula c v)

private lemma eval_cleared_slice (g : MvPolynomial ι ℂ) (x : ι → ℂ) (w : ℂ) :
    (P.cleared g x).eval w = MvPolynomial.eval (fun i => (P.num x i).eval w)
      (slice g (aeval w P.D)) := by
  rw [cleared, eval_finsetSum, slice, _root_.map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [eval_mul, eval_pow, eval_prod, eval_C, eval_map_algebraMap]

omit [Fintype ι] in
/-- At each parameter the perturbation translates the numerator coordinates
by a common scalar times the chosen coefficient vector. -/
theorem eval_perturb_num (m : ℕ) (a : ι → E) (x : ι → ℂ) (w : ℂ) (i : ι) :
    ((P.perturb m a).num x i).eval w =
      (P.num x i).eval w + w^2 * (w - 1) * w^m * algebraMap E ℂ (a i) := by
  simp only [num, perturb, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_map_algebraMap,
    map_add, map_mul, map_pow, map_sub, map_one, aeval_X, aeval_C]
  ring

/-- Outside zero and one there is no fixed zero of the cleared perturbations,
even at a pole. The numerator coordinates vary in a product of infinite sets. -/
theorem no_fixed_zero (x : ι → ℂ) (g : MvPolynomial ι ℂ) (hg : g ≠ 0)
    (m : ℕ) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    ∃ a : ι → E, (((P.perturb m a).cleared g x).eval w) ≠ 0 := by
  let _ : CharZero E := (algebraMap E ℂ).charZero
  let f (i : ι) (t : E) :=
    (P.num x i).eval w + w^2 * (w - 1) * w^m * algebraMap E ℂ t
  have hw : w^2 * (w - 1) * w^m ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (sub_ne_zero.mpr h1)) (pow_ne_zero _ h0)
  have hi (i : ι) : (Set.range (f i)).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b hab
    exact (algebraMap E ℂ).injective (mul_left_cancel₀ hw (add_left_cancel hab))
  by_contra! hz
  apply slice_ne_zero hg (aeval w P.D)
  refine MvPolynomial.funext_set (fun i => Set.range (f i)) hi ?_
  intro y hy
  choose a ha using fun i => hy i (Set.mem_univ i)
  have he : y = fun i => ((P.perturb m a).num x i).eval w := by
    funext i
    rw [P.eval_perturb_num]
    exact (ha i).symm
  rw [map_zero, he]
  simpa only [eval_cleared_slice, perturb] using hz a

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
