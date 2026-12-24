import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors
import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.Evaluation
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Radical

/-!
# Products of radicals over all sheets of a monomial, at every place

The factor `W_m` of the frame of [S] (`main.tex`, eq:frames-ramp,
l.9568–9577) is, on a joint eigenspace of the shears, the power series

  `H(v) = ∏_{b ∈ ℤ/N} (1 − ζ^{−b} v)^{j_b/N}`

in `v = m^{1/N}`. Estimating one radical at a time gives a denominator of
order `h log N` in degree `h`; the product over all sheets has only
`O(d (log N) h / N)` when the exponents `j_b` have vanishing `d`-th cyclic
difference ([S], Lemma frames-coeff, l.9671–9686). This is also what
manuscript/fxgrid.tex ("Shared scalar terms", l.80–87) uses for the shared
monomials: a term of degree `r` in the `N₀`-th root costs `O(r log N₀ / N₀)`.

openai/math proves both bounds for `ζ ∈ ℂ` and absolute values on `ℂ`
(`Radicals.valuation_coeff_cyclicRadicalProduct_le`,
`Radicals.norm_coeff_cyclicRadicalProduct_le`). Here the product is defined
over any field of characteristic zero, and the bounds are transferred to every
embedding into `completedAt v`, through `Puiseux.through_complex` (which uses
`ℂ_[p] ≃+* ℂ`).
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real PowerSeries
open OAI.NumberTheory.Transcendence.PadicSchanuel

variable {F F' : Type*} [Field F] [CharZero F] [Field F'] [CharZero F'] {N : ℕ} [NeZero N]

/-- The product `∏_b (1 − ζ^{−b} X)^{j_b/N}` over all sheets `b ∈ ℤ/N`, by the
binomial series. Over `ℂ` this is openai/math's `Radicals.cyclicRadicalProduct`. -/
def cyclicRadical (N : ℕ) [NeZero N] (ζ : F) (j : ZMod N → ℤ) : PowerSeries F :=
  ∏ b : ZMod N, rescale (-(ζ ^ (-b).val)) (binomialSeries F ((j b : ℚ) / N))

theorem map_cyclicRadical (f : F →+* F') (ζ : F) (j : ZMod N → ℤ) :
    PowerSeries.map f (cyclicRadical N ζ j) = cyclicRadical N (f ζ) j := by
  rw [cyclicRadical, cyclicRadical, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  ext i
  simp only [coeff_map, coeff_rescale, binomialSeries_coeff, Rat.smul_def, map_mul, map_neg,
    map_pow, mul_one, map_ratCast]

theorem coeff_map_cyclicRadical (f : F →+* F') (ζ : F) (j : ZMod N → ℤ) (h : ℕ) :
    f (coeff h (cyclicRadical N ζ j)) = coeff h (cyclicRadical N (f ζ) j) := by
  rw [← map_cyclicRadical, coeff_map]

/-- Over `ℂ` the product is openai/math's. -/
theorem cyclicRadical_complex (ζ : ℂ) (j : ZMod N → ℤ) :
    cyclicRadical N ζ j = Radicals.cyclicRadicalProduct ζ j := rfl

@[simp] theorem constantCoeff_cyclicRadical (ζ : F) (j : ZMod N → ℤ) :
    constantCoeff (cyclicRadical N ζ j) = 1 := by
  rw [cyclicRadical, map_prod]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply]
  simp

theorem cyclicRadical_add (ζ : F) (j k : ZMod N → ℤ) :
    cyclicRadical N ζ (j + k) = cyclicRadical N ζ j * cyclicRadical N ζ k := by
  simp only [cyclicRadical, Pi.add_apply, Int.cast_add, add_div, binomialSeries_add, map_mul,
    Finset.prod_mul_distrib]

@[simp] theorem cyclicRadical_zero (ζ : F) : cyclicRadical N ζ (0 : ZMod N → ℤ) = 1 := by
  simp [cyclicRadical]

/-! ### Substitution into a Puiseux series -/

variable {J K : Type} [Fintype J] [Field K] [CharZero K] {f : Puiseux J K}

/-- Substituted into a series `f` with positive exponents, the product is the
product of the signed powers of the radicals `(1 − ζ^{−b} f)^{1/N}`. -/
theorem plunge_cyclicRadical (hf : Based f) (ζ : K) (j : ZMod N → ℤ) :
    plunge hf (cyclicRadical N ζ j) =
      ∏ b : ZMod N, ((radical N (HahnSeries.C (-(ζ ^ (-b).val)) * f) ^ j b : (Puiseux J K)ˣ) :
        Puiseux J K) := by
  rw [cyclicRadical, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [plunge_rescale, radical_zpow (hf.mul_left (aground_C _))]

/-! ### Bounds at every place -/

/-- The constant of the archimedean bound of openai/math
(`Radicals.norm_coeff_cyclicRadicalProduct_le`). It depends only on `N`. -/
def archConst (N : ℕ) [NeZero N] : ℝ := (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose

theorem one_le_archConst : 1 ≤ archConst N :=
  (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose_spec.1

/-- Archimedean bound: `|c_h| ≤ A_N e^{h/N}` for exponents `|j_b| ≤ N`, uniformly in the
primitive root. -/
theorem norm_coeff_cyclicRadical_arch (σ : F →+* ℂ) {ζ : F} (hζ : IsPrimitiveRoot ζ N)
    (j : ZMod N → ℤ) (hj : ∀ b, |j b| ≤ N) (h : ℕ) :
    ‖σ (coeff h (cyclicRadical N ζ j))‖ ≤ archConst N * exp ((h : ℝ) / N) := by
  rw [coeff_map_cyclicRadical, cyclicRadical_complex]
  exact (Radicals.norm_coeff_cyclicRadicalProduct_le N).choose_spec.2 _
    (hζ.map_of_injective σ.injective) j hj h

/-- Finite places: the cancellation over all sheets ([S], Lemma frames-coeff). If the
`d`-th cyclic difference of the exponents vanishes modulo `N`, the coefficient of degree
`h` costs at most `4 d h / N` times `log ‖N‖_v⁻¹`. -/
theorem norm_coeff_cyclicRadical_finite {v : Option Nat.Primes} (hv : v ≠ none)
    (σ : F →+* completedAt v) {ζ : F} (hζ : IsPrimitiveRoot ζ N) (j : ZMod N → ℤ) (d : ℕ)
    (hj : Radicals.cyclicDifference^[d] (fun b => (j b : ZMod N)) = 0) (h : ℕ) :
    ‖σ (coeff h (cyclicRadical N ζ j))‖ ≤ exp (4 * d * wild v N / N * h) := by
  obtain ⟨φ, w, hw, ha⟩ := through_complex v
  let τ : F →+* ℂ := φ.toRingHom.comp σ
  have key := Radicals.valuation_coeff_cyclicRadicalProduct_le (ha hv)
    (hζ.map_of_injective τ.injective) j d hj h
  rw [← cyclicRadical_complex, ← coeff_map_cyclicRadical] at key
  have hN : w (N : ℂ) = ‖(N : completedAt v)‖ := by rw [← hw (N : completedAt v), map_natCast φ]
  rw [← hw]
  refine key.trans (le_of_eq (congrArg exp ?_))
  rw [hN, wild, ite_eq_right hv]
  ring

end

end SectionConjecture.LogBound.ScalarGates
