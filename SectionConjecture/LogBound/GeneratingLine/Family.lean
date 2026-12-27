import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import SectionConjecture.LogBound.GeneratingLine.LineFraction
import SectionConjecture.LogBound.GeneratingLine.Pullback

/-! Perturb the numerator with independent indeterminates. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

local notation "Par" => MvPolynomial ι ℂ
local notation "ιC" => (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)

/-- The change to the numerator of each coordinate is this fixed
polynomial times an independent parameter. -/
def factor (m : ℕ) : ℂ[X] := X ^ 2 * (X - 1) * X ^ m

def universalNum (P : Formula c v) (m : ℕ) (x : ι → ℂ) (i : ι) : Par[X] :=
  (P.num x i).map ιC + (factor m).map ιC * C (MvPolynomial.X i)

/-- Before dividing by the prescribed cusp factors. -/
def universal (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ) (x : ι → ℂ) :
    Par[X] :=
  ∑ d ∈ g.support, C (ιC (g.coeff d)) *
    ((P.D.map (algebraMap E ℂ)).map ιC) ^ (g.totalDegree - d.sum (fun _ e => e)) *
    ∏ i, P.universalNum m x i ^ d i

omit [Fintype ι] in
theorem map_eval_C (p : ℂ[X]) (a : ι → ℂ) :
    (p.map ιC).map (MvPolynomial.eval a) = p := by
  rw [map_map]
  exact (congrArg (fun f => p.map f) (show (MvPolynomial.eval a).comp ιC =
    RingHom.id _ from RingHom.ext fun _ => MvPolynomial.eval_C _)).trans map_id

omit [Fintype ι] in
theorem universalNum_spec (P : Formula c v) (m : ℕ) (x : ι → ℂ) (a : ι → E) (i : ι) :
    (P.universalNum m x i).map (MvPolynomial.eval (algebraMap E ℂ ∘ a)) =
      (P.perturb m a).num x i := by
  rw [universalNum, Polynomial.map_add, Polynomial.map_mul, map_eval_C, map_eval_C,
    Polynomial.map_C, MvPolynomial.eval_X, Function.comp_apply]
  simp only [factor, num, perturb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  ring

theorem universal_spec (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ) (x : ι → ℂ)
    (a : ι → E) :
    (P.universal m g x).map (MvPolynomial.eval (algebraMap E ℂ ∘ a)) =
      (P.perturb m a).cleared g x := by
  simp only [universal, cleared, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_prod, Polynomial.map_C, MvPolynomial.eval_C, map_eval_C, universalNum_spec]
  rfl

omit [Fintype ι] in
/-- An identity tested at every ground-field perturbation is an identity
in the parameter ring, even at a complex horizontal input. -/
theorem family_ext (p q : Par[X])
    (h : ∀ a : ι → E, p.map (MvPolynomial.eval (algebraMap E ℂ ∘ a)) =
      q.map (MvPolynomial.eval (algebraMap E ℂ ∘ a))) : p = q := by
  let _ : CharZero E := (algebraMap E ℂ).charZero
  ext n : 1
  refine MvPolynomial.funext_set (fun _ => Set.range (algebraMap E ℂ))
    (fun _ => Set.infinite_range_of_injective (algebraMap E ℂ).injective) fun z hz => ?_
  choose a ha using fun i => hz i (Set.mem_univ i)
  rw [← show algebraMap E ℂ ∘ a = z from funext ha]
  simpa only [coeff_map] using congrArg (fun t : ℂ[X] => t.coeff n) (h a)

/-- The universal remaining divisor after removing the prescribed cusp zeros. -/
def remaining (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ) (x : ι → ℂ) :
    Par[X] :=
  P.universal m g x /ₘ X ^ 2

theorem remaining_spec (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ) (x : ι → ℂ)
    (a : ι → E) {Q : ℂ[X]} (h : (P.perturb m a).cleared g x = X ^ 2 * Q) :
    (P.remaining m g x).map (MvPolynomial.eval (algebraMap E ℂ ∘ a)) = Q := by
  rw [remaining, map_divByMonic _ (monic_X_pow 2), universal_spec, h, Polynomial.map_pow,
    Polynomial.map_X, mul_divByMonic_cancel_left _ (monic_X_pow 2)]

theorem remaining_mul (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ) (x : ι → ℂ)
    (h : ∀ a : ι → E, ∃ Q : ℂ[X], (P.perturb m a).cleared g x = X ^ 2 * Q) :
    P.universal m g x = X ^ 2 * P.remaining m g x := by
  apply family_ext (E := E)
  intro a
  obtain ⟨Q, hQ⟩ := h a
  rw [P.universal_spec, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    P.remaining_spec m g x a hQ, hQ]

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
