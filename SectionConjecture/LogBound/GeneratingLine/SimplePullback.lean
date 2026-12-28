import SectionConjecture.LogBound.GeneratingLine.FlipDescent
import SectionConjecture.LogBound.GeneratingLine.AffineSquarefree
import SectionConjecture.LogBound.GeneratingLine.Family
import Mathlib.Tactic.Ring

/-! The independent coefficients give an invertible affine substitution
over the field of rational functions of the line parameter. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

local notation "L" => FractionRing ℂ[X]
local notation "ρ" => (algebraMap ℂ[X] L)
local notation "κ" => (MvPolynomial.C : L →+* MvPolynomial ι L)
local notation "ιC" => (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)

private theorem homogeneous_eval {R : Type} [CommRing R] (f : ℂ →+* R) (d : R)
    (u z : ι → R) (hz : ∀ i, u i = d * z i) (g : MvPolynomial ι ℂ) :
    (∑ e ∈ g.support, f (g.coeff e) * d ^ (g.totalDegree - e.sum (fun _ n => n)) *
      ∏ i, u i ^ e i) =
      d ^ g.totalDegree * MvPolynomial.eval₂ f z g := by
  rw [MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [hz, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum _ _ d,
    ← Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]
  conv_rhs => rw [← Nat.sub_add_cancel (MvPolynomial.le_totalDegree he), pow_add]
  ring

omit [Fintype ι] in
theorem pole_ne (P : Formula c v) : P.D.map (algebraMap E ℂ) ≠ 0 := by
  have hD : P.D ≠ 0 := fun h => P.at_zero (by rw [h, eval_zero])
  exact (Polynomial.map_ne_zero hD)

omit [Fintype ι] in
private theorem factor_ne (m : ℕ) : factor m ≠ 0 := by
  have h : (X : ℂ[X]) - 1 ≠ 0 := by
    intro he
    have e := congrArg (eval 0) he
    simp at e
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ X_ne_zero) h) (pow_ne_zero _ X_ne_zero)

/-- Over the rational function field, the homogenized complement
differs by a unit from an affine transform of the squarefree polynomial. -/
theorem universal_squarefree (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ)
    (sq : Squarefree g) (x : ι → ℂ) :
    Squarefree (MvPolynomial.map ρ (flipVariables ι (P.universal m g x))) := by
  let D := P.D.map (algebraMap E ℂ)
  let a (i : ι) := ρ (P.num x i) / ρ D
  let b := ρ (factor m) / ρ D
  let z (i : ι) := κ (a i) + κ b * MvPolynomial.X i
  let u (i : ι) := κ (ρ (P.num x i)) + κ (ρ (factor m)) * MvPolynomial.X i
  have hi : Function.Injective ρ := IsFractionRing.injective _ _
  have hd : ρ D ≠ 0 := (map_ne_zero_iff ρ hi).mpr P.pole_ne
  have hb : b ≠ 0 := div_ne_zero ((map_ne_zero_iff ρ hi).mpr (factor_ne m)) hd
  have hu (i : ι) : u i = κ (ρ D) * z i := by
    unfold u z a b
    rw [mul_add, ← mul_assoc, ← _root_.map_mul, ← _root_.map_mul,
      mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
  have H : Squarefree (MvPolynomial.eval₂ ((κ).comp ((ρ).comp C)) z g) := by
    rw [← bind_map]
    exact affine_squarefree _ (squarefree_mv_fraction g sq) a b hb
  have e : MvPolynomial.map ρ (flipVariables ι (P.universal m g x)) =
      κ (ρ D) ^ g.totalDegree * MvPolynomial.eval₂ ((κ).comp ((ρ).comp C)) z g := by
    rw [← homogeneous_eval _ _ u z hu]
    simp only [universal, universalNum, _root_.map_sum, _root_.map_mul, _root_.map_pow,
      _root_.map_prod, _root_.map_add, flip_C, flip_map_C, MvPolynomial.map_C,
      MvPolynomial.map_X, RingHom.comp_apply, u, D]
  rw [e]
  have hunit := ((isUnit_iff_ne_zero.mpr hd).map κ).pow g.totalDegree
  exact squarefree_mul_iff.mpr ⟨hunit.isRelPrime_left, hunit.squarefree, H⟩

theorem remaining_squarefree (P : Formula c v) (m : ℕ) (g : MvPolynomial ι ℂ)
    (sq : Squarefree g) (x : ι → ℂ)
    (mul : P.universal m g x = X ^ 2 * P.remaining m g x)
    (fixed : ∀ w : ℂ, (P.remaining m g x).eval (ιC w) ≠ 0) :
    Squarefree (P.remaining m g x) := by
  apply squarefree_of_flip _ _ fixed
  have h := P.universal_squarefree m g sq x
  rw [mul, _root_.map_mul, _root_.map_mul] at h
  exact h.of_mul_right

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
