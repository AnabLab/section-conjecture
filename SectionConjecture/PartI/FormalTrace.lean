import SectionConjecture.AbelianVarieties.FormalCoordinates
import SectionConjecture.PartI.FrobeniusCongruence
import SectionConjecture.PartI.TraceCoordinates
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.PartI.FrobeniusBound

/-!
# The trace of a formal point in formal coordinates

The steps of the proof of `PartI.uniform_formal_trace` (Lemma 2.2, `intnorms.tex`, lines
103–198, uniformly as in Lemma 4.1). Formal coordinates `χ` of the good model
(`nonempty_formalCoordinates`) turn the statement into one about the formal group law `χ.law`
over `O_E` and the series

  `S(T) = ∑^F_τ T τ(w) ∈ T ℂ_p[[T]]^g` (lines 174–181),

the formal sum, over the `E`-embeddings `τ : M → ℂ_p`, of `T` times the conjugates of the
coordinates `w` of the point (`traceSeries`).

* `FormalCoordinates.frobeniusCongruence` (lines 113–147): the Frobenius bound on the special
  fibre gives `MvFormalGroup.FrobeniusCongruence` for the law.
* `exists_norm_coeff_traceSeries_le` (lines 127–198): for any commutative law over `O_E` with
  this congruence, every coefficient of `S(T)` has valuation at least `∂(M/E)/D - C`. The
  constant depends only on `p`, `D` and the ramification bound `e`.
* `exists_coord_reductionMod_pointTrace_eq_zero` (lines 174–181): `S(1)` gives the coordinates of
  the group trace. So, if every coefficient of `S(T)` is divisible by `p^n`, the trace is zero
  modulo `p^n`.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- **The series `S(T)`** of Lemma 2.2 (`intnorms.tex`, lines 174–181): the formal sum, for the
law `F` over `O ⊆ E`, of the tuples `T τ(w)` over the `E`-embeddings `τ : M → ℂ_p`. The
coefficients of `F` are mapped to `ℂ_p` through `E`. -/
def traceSeries {E : Type} [Field E] [Algebra E ℂ_[p]] {O : ValuationSubring E} {g : ℕ}
    (F : MvFormalGroup O g) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M]
    (w : Fin g → M) : Fin g → PowerSeries ℂ_[p] :=
  ((Finset.univ : Finset (M →ₐ[E] ℂ_[p])).toList.map fun τ i =>
      PowerSeries.C (τ (w i)) * PowerSeries.X).foldr
    (F.addVia ((algebraMap E ℂ_[p]).comp (algebraMap O E))) 0

variable {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] {A : SAV.AbVar E}

/-- **The Frobenius congruence** (Lemma 2.2, `intnorms.tex`, lines 113–147). If the special fibre
of `𝒜` satisfies the Frobenius bound with exponent `D`, then in formal coordinates
`[p^(r(D-1))]_F` is congruent modulo the maximal ideal of `O_E` to a series in the
`X_i^(p^(rD))`, for every `r ≥ 1`.

Proof sketch. Put `q = p^(rD)` and `m = r(D-1)`. Over `R = k̄[Y]/(Y_i^q)`, with `k̄` the
geometric residue field, the point with coordinates `Y` is killed by the Frobenius `F^(rD)`,
since its coordinates become `Y_i^q = 0`. `FrobeniusBound.iterate` gives `[p^m] Y = 0`, so
`[p^m]_F(Y) ≡ 0` modulo `(𝔪_E, Y_i^q)`. As `[p^m]_F` is a homomorphism, this gives
`[p^m]_F(X +_F Y) ≡ [p^m]_F(X)` modulo `(𝔪_E, Y_i^q)`. Over the residue field, a series `φ` with
this property lies in `k[[X_i^q]]`: the derivative in `Y` at `0` shows that all partial
derivatives of `φ` vanish, so `φ = φ₁(X^p)`, and `φ₁` has the same property for the twisted law
`F^(p)` and `q/p`. -/
theorem _root_.SAV.AbVar.GoodModel.FormalCoordinates.frobeniusCongruence {D : ℕ}
    {𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))} (χ : 𝒜.FormalCoordinates)
    (h𝒜 : 𝒜.FrobeniusBound p D) : χ.law.FrobeniusCongruence p D := by
  have := charP_residueField_placeSubring p (algebraMap E ℂ_[p])
  exact χ.frobeniusCongruence_of_frobeniusBound p h𝒜

/-- **The coefficients of `S(T)`** (Lemma 2.2, `intnorms.tex`, lines 127–198, uniformly as in
Lemma 4.1, `splitlocal.tex`, lines 193–202). There is `C`, depending only on `p`, `D` and the
bound `e` on the absolute ramification index of `E`, with the following property. Let `F` be a
commutative formal group law over `O_E` with the Frobenius congruence for `D`, and let `w` be
a tuple in the maximal ideal of a finite extension `M/E`. If `r ≥ 1` and `∂(M/E) ≥ D(r + C)`, then
every coefficient of `S(T)` has valuation at least `r`. The hypothesis on `E` is
`AbsoluteRamificationIndexLE p E e` from `UniformTrace.lean`, written out.

Proof in the manuscript. Let `ℓ = ∑ c_I X^I` be the logarithm of `F`, with
`v_p(c_I) ≥ -v_p(|I|)`. The congruence gives `eq:multival`,
`v_p(c_I) ≥ -(1 - 1/D) t(I) - C₁` with `t(I) = min_{I_i > 0} v_p(I_i)` (lines 128–147).
`eq:diffmet` and `eq:tracepower` give `v_p(Tr_{M/E}(w^I)) ≥ max(t(I), ∂(M/E)) - C₂`
(lines 149–172). Since `ℓ(S(T)) = ∑_I c_I Tr_{M/E}(w^I) T^|I|`, every coefficient of `ℓ(S(T))`
has valuation at least `∂(M/E)/D - C₁ - C₂`. The degree induction (lines 183–196) transfers
this bound to the coefficients of `S(T)`. None of the constants depends on `g`.

This needs further decomposition. -/
theorem exists_norm_coeff_traceSeries_le {D e : ℕ} (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]],
      (∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖) →
      ∀ (g : ℕ) (F : MvFormalGroup (placeSubring p (algebraMap E ℂ_[p])) g), F.IsComm →
        F.FrobeniusCongruence p D →
        ∀ (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (w : Fin g → M),
          (∀ i, ‖(w i : ℂ_[p])‖ < 1) → ∀ r : ℝ, 1 ≤ r → D * (r + C) ≤ different p E M →
            ∀ i n, ‖PowerSeries.coeff n (traceSeries p F M w i)‖ ≤ (p : ℝ) ^ (-r) := by
  sorry

/-- **From `S(T)` to the group trace** (Lemma 2.2, `intnorms.tex`, lines 174–181). Let
`P ∈ A(M)` reduce to zero, with coordinates `w` in the maximal ideal of `M`. If every coefficient
of `S(T)` is divisible by `p^n` in `O_{ℂ_p}`, then the group trace `Tr_{M/E} P` is zero modulo
`p^n`.

Proof sketch. By naturality of the coordinates along the embeddings `τ : O_M → O_{ℂ_p}`, the
coordinates of `τ(P)` are `τ(w)`. By `coord_add`, the coordinates of the trace are `S(1)`. More
precisely, work over the Artinian quotient `R = O_{M'}/p^n` for a finite `M'/M` containing all
`τ(M)`, where power series can be evaluated at the nilpotent coordinates. The map
`X_τ ↦ T τ(w)` into `R[T]` followed by `T ↦ 1` is the evaluation at the `τ(w)`, and the
coefficients of the image of the iterated law are those of `S(T)` modulo `p^n`, which vanish. So
the coordinates of the trace over `R` vanish, and so does the trace. Mapping `R` to
`O_{ℂ_p}/p^n` gives the claim. -/
theorem exists_coord_reductionMod_pointTrace_eq_zero
    (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) (χ : 𝒜.FormalCoordinates)
    (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (P : A.Point M)
    (hP : 𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val P) = 0) :
    ∃ w : Fin χ.dim → M, (∀ i, ‖(w i : ℂ_[p])‖ < 1) ∧ ∀ n : ℕ,
      (∀ i m, ‖PowerSeries.coeff m (traceSeries p χ.law M w i)‖ ≤ ‖(p : ℂ_[p])‖ ^ n) →
        𝒜.reductionMod (W := PadicComplexInt p) rfl
          (Ideal.span {(p : PadicComplexInt p) ^ n}) (pointTrace p A M P) = 0 :=
  reductionMod_pointTrace_eq_zero_of_foldr p M 𝒜 χ P hP

end SectionConjecture.PartI
