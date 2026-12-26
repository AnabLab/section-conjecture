import SectionConjecture.Standard.LocalDivisibleVanishing

/-!
# Cohomology of the units over an extension with all `q`-power roots of unity

Let `K` be a nonarchimedean local field of characteristic zero, `H` a closed subgroup of
`G_K = Gal(Kˢ/K)` with fixed field `F`, and `n` an integer such that `F` contains the roots of unity
of order `q ^ k` for every prime `q ∣ n` and every `k`. Then multiplication by `n` is bijective on
`Hⁱ(H, (Kˢ)ˣ)` for all `i ≥ 1` (`bijective_nsmul_continuousCohomology_unitsCoeff`). Nothing is
assumed about the divisibility of `Fˣ`.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
  TauCeti.ContinuousCohomology

variable (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {H : Subgroup (AbsoluteGaloisGroup K)}

/-- **Multiplication by `n` is bijective on `Hⁱ(H, (Kˢ)ˣ)`, `i ≥ 1`,** if `H` fixes the roots of
unity of order `q ^ k` for all primes `q ∣ n` and all `k`. In degree one the group vanishes by
Hilbert 90. In degree two it is `Br(F)`, whose `q`-torsion vanishes because `q ^ ∞` divides the
degree `[F : K]`. In higher degrees one uses that `G_K` has cohomological dimension two.

J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
proof of (8.5.5), p. 477, and Corollary 7.1.6 and Theorem 7.1.8. -/
theorem bijective_nsmul_continuousCohomology_unitsCoeff
    (hH : IsClosed (H : Set (AbsoluteGaloisGroup K))) {n : ℕ} (hn : n ≠ 0)
    (hμ : ∀ q : ℕ, q.Prime → q ∣ n → ∀ (k : ℕ) (h : H) (x : KummerCoeff K (q ^ k)), h • x = x)
    (i : ℕ) :
    Function.Bijective fun x : continuousCohomology (i + 1)
      (ofDiscreteModule ℤ H (UnitsCoeff K)) ↦ n • x := by
  sorry

end SectionConjecture.Standard
