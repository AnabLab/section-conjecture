import SectionConjecture.Curves.DivisorClasses
import SectionConjecture.Curves.Pi1

/-!
# Kummer theory for two rational points with the same section

Draft Cor 9.4 (`cor:full`), last sentence: "Injectivity follows by Abel embedding and Kummer
theory on the finitely generated Mordell–Weil group." This file states the Kummer theory
step. With the finite generation of `Pic⁰(F/K)` (`Divisor.fg_pic0`) it shows that `P - Q` is
principal, and `Place.eq_of_ord_eq_single_sub_single` then gives `P = Q` in positive genus
(`pointSection_injective`).
-/

namespace SectionConjecture

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- **Kummer theory for two points with the same section.** Draft Cor 9.4 (`cor:full`), last
sentence. If one Galois section `s` is a point section for two rational places `P` and `Q`,
then for every `N ≥ 1` the class of `P - Q` is divisible by `N` in `Pic⁰(F/K)`: some
`P - Q - N E` is principal.

Proof outline. Let `J` be the Jacobian. As `F/K` has a rational place, `J(K) = Pic⁰(F/K)`.
The Abel embedding based at `Q` identifies `Δ_X^{ab}` with the Tate module of `J`,
equivariantly for `G_K`, so `Δ_X^{ab}/N ≅ J[N]`. The Kummer map
`J(K)/N J(K) ↪ H¹(G_K, J[N])` sends the class of `P - Q` to the difference of the classes in
`H¹(G_K, Δ_X^{ab}/N)` of the point sections of `P` and `Q`, both pushed to the quotient
`π₁(X)/[Δ_X, Δ_X]Δ_X^N`. Here both are `s`, so the difference vanishes and `[P - Q] ∈ N J(K)`.
See J. Stix, *Rational points and arithmetic of fundamental groups*, LNM 2054, the
abelianization of the section map. lana-agents `curves-jacobian` proves this argument in
`pi1`'s Galois model (`CurvesJacobian.LocAn.placeOfF_eq_of_xSectionGk_conj`, via
`CurvesJacobian.Kummer.eta_eq_one_iff`).

This needs further decomposition. -/
theorem exists_sub_nsmul_mem_principals_of_isPointSection [NumberField K]
    (hF : IsCurveFunctionField K F) (s : GaloisSection K F) {P Q : Place K F}
    (hP : P.IsRational) (hQ : Q.IsRational) (hsP : IsPointSection K F P s)
    (hsQ : IsPointSection K F Q s) (N : ℕ) (hN : 0 < N) :
    ∃ E : Divisor K F,
      Finsupp.single P 1 - Finsupp.single Q 1 - N • E ∈ Divisor.principals K F := by
  sorry

end SectionConjecture
