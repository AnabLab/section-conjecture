import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Formal group laws in several variables

The proof of Lemma 2.2 (`lem:large`, `intnorms.tex`, lines 103–198) uses the formal group law
`𝓕` of a good model over `O_E`, in `g = dim B` variables. Mathlib's `FormalGroup` has only one
variable. This file sets up the `g`-dimensional version with the same conventions, together
with the few operations that the proof needs.

* `MvFormalGroup R g`: a tuple `F = (F_j)_{j < g}` of power series over `R` in the variables
  `X_i = (0, i)` and `Y_i = (1, i)`, with `F(X, Y) = X + Y + (terms of degree ≥ 2)` and
  `F(F(X, Y), Z) = F(X, F(Y, Z))`. `MvFormalGroup.IsComm` says `F(X, Y) = F(Y, X)`.
* `MvFormalGroup.addVia φ a b`: the formal sum `F(a, b)` of two tuples of power series without
  constant term, with the coefficients of `F` mapped along `φ : R →+* S`.
* `MvFormalGroup.nsmul F n`: the series `[n]_F(X)`, with `[0] = 0` and `[n + 1] = F(X, [n])`.
* `MvFormalGroup.FrobeniusCongruence F p D`: for every `r ≥ 1`, `[p^(r(D-1))]_F` is
  congruent modulo the maximal ideal to a series in the `X_i^(p^(rD))` (lines 113–147).
* `MvFormalGroup.IsLogarithm F φ ℓ`: `ℓ` is a logarithm of `F`, with coefficients in an algebra
  over `R` given by `φ`.

Two steps of Lemma 2.2 need only these definitions:
* `MvFormalGroup.exists_isLogarithm`: a commutative law has a logarithm `ℓ = ∑ c_I X^I` with
  `I_i c_I` integral (lines 127–133).
* `MvFormalGroup.coeff_eq_zero_of_subst_law_sub`, in characteristic `p`: a series invariant under
  translation modulo `Y_i^q` is a series in the `X_i^q` (lines 113–126).
-/

noncomputable section

namespace SectionConjecture

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ}

/-- Substitute the tuples `a` and `b` for the two blocks of variables `X_i = (0, i)` and
`Y_i = (1, i)` of a power series `f(X, Y)`. -/
def MvFormalGroup.subst₂ {S τ : Type*} [CommRing S] [Algebra R S]
    (f : MvPowerSeries (Fin 2 × Fin g) R) (a b : Fin g → MvPowerSeries τ S) :
    MvPowerSeries τ S :=
  MvPowerSeries.subst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2) f

/-- **A formal group law in `g` variables** over `R` (M. Hazewinkel, *Formal Groups and
Applications*, §9.1): power series `F_j(X, Y)`, `j < g`, in the variables `X_i = (0, i)` and
`Y_i = (1, i)`, with `F(X, Y) ≡ X + Y` modulo terms of degree `2` and `F(F(X, Y), Z) =
F(X, F(Y, Z))`. As for Mathlib's one-dimensional `FormalGroup`, `F(X, 0) = X` and `F(0, Y) = Y`
follow from these axioms. -/
structure MvFormalGroup (R : Type*) [CommRing R] (g : ℕ) where
  /-- The components `F_j(X, Y)` of the law. -/
  law : Fin g → MvPowerSeries (Fin 2 × Fin g) R
  constantCoeff_law (j : Fin g) : constantCoeff (law j) = 0
  coeff_law_single (j : Fin g) (a : Fin 2) (i : Fin g) :
    coeff (Finsupp.single (a, i) 1) (law j) = if i = j then 1 else 0
  assoc (j : Fin g) :
    MvFormalGroup.subst₂ (law j)
        (fun i => MvFormalGroup.subst₂ (law i) (fun i => X (R := R) ((0 : Fin 3), i))
          (fun i => X (R := R) ((1 : Fin 3), i)))
        (fun i => X (R := R) ((2 : Fin 3), i)) =
      MvFormalGroup.subst₂ (law j) (fun i => X (R := R) ((0 : Fin 3), i))
        (fun i => MvFormalGroup.subst₂ (law i) (fun i => X (R := R) ((1 : Fin 3), i))
          (fun i => X (R := R) ((2 : Fin 3), i)))

namespace MvFormalGroup

variable (F : MvFormalGroup R g)

/-- A formal group law is **commutative** if `F(X, Y) = F(Y, X)`. -/
def IsComm : Prop :=
  ∀ j, subst₂ (F.law j) (fun i => X (R := R) ((1 : Fin 2), i))
    (fun i => X (R := R) ((0 : Fin 2), i)) = F.law j

/-- The formal sum `F(a, b)` of two tuples of power series, the coefficients of `F` being
mapped to `S` along `φ`. It is meant for tuples without constant term. -/
def addVia {S τ : Type*} [CommRing S] (φ : R →+* S) (a b : Fin g → MvPowerSeries τ S) :
    Fin g → MvPowerSeries τ S :=
  fun j => subst₂ ((F.law j).map φ) a b

/-- The multiplication-by-`n` series `[n]_F(X)`: `[0] = 0` and `[n + 1] = F(X, [n])`. -/
def nsmul : ℕ → Fin g → MvPowerSeries (Fin g) R
  | 0 => 0
  | n + 1 => F.addVia (RingHom.id R) (fun i => X i) (nsmul n)

/-- **The Frobenius congruence** of Lemma 2.2 (`intnorms.tex`, lines 113–147). For every
`r ≥ 1`, the series `[p^(r(D-1))]_F` is congruent modulo the maximal ideal of `R` to a series
in the `X_i^(p^(rD))`: its coefficient at every exponent `I` with some `I_i` not divisible by
`p^(rD)` lies in the maximal ideal. In the manuscript this comes from the factorization of
`[p^(r(D-1))]` through `F^(rD)` on the special fibre. -/
def FrobeniusCongruence [IsLocalRing R] (p D : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ (j : Fin g) (I : Fin g →₀ ℕ), (∃ i, ¬ p ^ (r * D) ∣ I i) →
    coeff I (F.nsmul (p ^ (r * (D - 1))) j) ∈ IsLocalRing.maximalIdeal R

/-- `ℓ` is **a logarithm** of `F` (`intnorms.tex`, lines 127–133), with coefficients in `K`
through `φ : R →+* K`: a tuple of power series over `K` with zero constant term and linear part
`X`, such that `ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)`. -/
def IsLogarithm {K : Type*} [CommRing K] (φ : R →+* K) (ℓ : Fin g → MvPowerSeries (Fin g) K) :
    Prop :=
  (∀ k, constantCoeff (ℓ k) = 0) ∧
    (∀ k i, coeff (Finsupp.single i 1) (ℓ k) = if i = k then 1 else 0) ∧
    ∀ k, MvPowerSeries.subst (fun i => (F.law i).map φ) (ℓ k) =
      MvPowerSeries.subst (fun i => X (R := K) ((0 : Fin 2), i)) (ℓ k) +
        MvPowerSeries.subst (fun i => X (R := K) ((1 : Fin 2), i)) (ℓ k)

/-- **The logarithm and its integrality** (Lemma 2.2, `intnorms.tex`, lines 127–133). A
commutative formal group law `F` over `R` has a logarithm `ℓ = ∑ c_I X^I` over every `ℚ`-algebra
`K` under `R`, such that `I_i c_I` comes from `R` for all `I` and `i`. In particular `|I| c_I`
comes from `R`: this is the preliminary estimate `v_p(c_I) ≥ -v_p(|I|)` of the manuscript, "by
radial integration of the integral invariant forms".

Proof sketch. The matrix `J(X) = (∂F_i/∂Y_j(X, 0))` is congruent to the identity modulo `X`, so
it is invertible over `R[[X]]`. The components of `J(X)⁻¹ dX` are invariant `1`-forms with
coefficients in `R`. They are closed: their differentials are invariant `2`-forms, determined by
their values at `0`, where they come from the antisymmetric part of the quadratic terms of `F`.
That part vanishes since `F` is commutative. Over `K`, integrate to `ℓ` with `ℓ(0) = 0` and
`dℓ = J(X)⁻¹ dX`. By invariance, `ℓ(F(X, Y)) - ℓ(X) - ℓ(Y)` has zero partial derivatives, and it
vanishes at `0`. Finally, `I_i c_I` is the coefficient of `X^(I - e_i)` in `∂ℓ_k/∂X_i`. -/
theorem exists_isLogarithm {K : Type*} [CommRing K] [Algebra ℚ K] (φ : R →+* K)
    (hF : F.IsComm) :
    ∃ ℓ : Fin g → MvPowerSeries (Fin g) K, F.IsLogarithm φ ℓ ∧
      ∀ k (I : Fin g →₀ ℕ) i, ∃ a : R, φ a = (I i : K) * coeff I (ℓ k) := by
  sorry

/-- **Series invariant modulo `Y^q` are series in `X^q`** (Lemma 2.2, `intnorms.tex`,
lines 113–126, in formal coordinates). Let `k` have characteristic `p` and `q = p^s`. If a power
series `φ` over `k` satisfies `φ(F(X, Y)) ≡ φ(X)` modulo `(Y_1^q, …, Y_g^q)`, then `φ` is a series
in the `X_i^q`: its coefficient at every exponent `I` with some `I_i` not divisible by `q`
vanishes. Applied to `φ = [p^(r(D-1))]_F` modulo `𝔪_E`, this turns the kernel criterion for
`[p^(r(D-1))]` and `F^(rD)` into `MvFormalGroup.FrobeniusCongruence`.

Proof sketch. Induction on `s`; for `s = 0` there is nothing to prove. The coefficient of `Y_j`
in `φ(F(X, Y)) - φ(X)` is `∑_i ∂_iφ(X) ∂F_i/∂Y_j(X, 0)`. The matrix `(∂F_i/∂Y_j(X, 0))` is
congruent to the identity modulo `X`, so it is invertible, and every partial derivative of `φ`
vanishes. As `p` is zero in `k`, this gives `φ = φ₁(X_1^p, …, X_g^p)`. Since
`F(X, Y)^p = F^(p)(X^p, Y^p)`, where `F^(p)` has the coefficients of `F` raised to the power
`p`, the series `φ₁` satisfies the hypothesis for the formal group law `F^(p)` and `s - 1`. -/
theorem coeff_eq_zero_of_subst_law_sub {k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (F : MvFormalGroup k g) (s : ℕ) (φ : MvPowerSeries (Fin g) k)
    (h : ∀ J : Fin 2 × Fin g →₀ ℕ, (∀ i, J ((1 : Fin 2), i) < p ^ s) →
      coeff J (MvPowerSeries.subst F.law φ -
        MvPowerSeries.subst (fun i => X (R := k) ((0 : Fin 2), i)) φ) = 0)
    (I : Fin g →₀ ℕ) (hI : ∃ i, ¬ p ^ s ∣ I i) : coeff I φ = 0 := by
  sorry

end MvFormalGroup

end SectionConjecture
