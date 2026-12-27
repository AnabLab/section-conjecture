import SectionConjecture.LogBound.ShortTranslations.Basis

/-!
# From ordinary monomial to falling factorial coefficients

Sections 14 and 17. The geometric polynomial `P` of §14 (`eq:relative`, Lemma 14.1
`lem:pathdivision`) is read in ordinary monomial coefficients, as in
`JointPlan.Centres.polynomial`, while `write` and `Frame.act` use the falling factorial basis
of Theorem 17.4 (`thm:short`). The two bases differ by an integral unitriangular matrix, so
the conversion needs no division in the coefficient ring
(`blueprint/Proof-PolynomialCoordinates.md`, §3).
-/

namespace SectionConjecture.LogBound.ShortTranslations

noncomputable section

open Ranks DigitBlocks
variable {h d b : ℕ}
open MvPolynomial

variable {R : Type} [CommRing R]

/-- The polynomial with the given ordinary monomial coefficients, with its degree cutoff.
Compare `bounded`, which reads falling factorial coefficients. -/
def ordinary (R : Type) [CommRing R] (h d : ℕ) :
    (Request h d → R) →ₗ[R] restrictTotalDegree (Fin h) R d :=
  (Fintype.linearCombination R fun μ : Request h d =>
      monomial (Finsupp.equivFunOnFinite.symm μ.exp) (1 : R)).codRestrict _ fun x => by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _
      ((monomial_mem_restrictSupport R).mpr (.inl (indices h d μ).property))

/-- The polynomial with ordinary monomial coefficients, as an element of the polynomial
ring. -/
theorem ordinary_apply (x : Request h d → R) :
    (ordinary R h d x : MvPolynomial (Fin h) R) =
      ∑ μ, x μ • monomial (Finsupp.equivFunOnFinite.symm μ.exp) 1 :=
  rfl

/-- Each ordinary coordinate is the coefficient of its monomial. -/
theorem coeff_ordinary (x : Request h d → R) (ν : Request h d) :
    (ordinary R h d x : MvPolynomial (Fin h) R).coeff (Finsupp.equivFunOnFinite.symm ν.exp) =
      x ν := by
  have hinj : ∀ μ : Request h d, Finsupp.equivFunOnFinite.symm μ.exp =
      Finsupp.equivFunOnFinite.symm ν.exp ↔ μ = ν := fun μ =>
    ⟨fun he => Request.ext fun i => by simpa using congrArg (fun f : Fin h →₀ ℕ => f i) he,
      fun hμ => hμ ▸ rfl⟩
  rw [ordinary_apply]
  simp only [coeff_sum, coeff_smul, coeff_monomial, hinj, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Distinct ordinary coordinates give distinct polynomials. -/
theorem ordinary_injective : Function.Injective (ordinary R h d) := fun x y hxy =>
  funext fun ν => by rw [← coeff_ordinary x ν, ← coeff_ordinary y ν, hxy]

/-- The conversion `B` from ordinary monomial to falling factorial coefficients
(`blueprint/Proof-PolynomialCoordinates.md`, §3). Its defining property (`write_fromMonomial`)
is that `write R h d (fromMonomial R h d x)` is the polynomial `∑ μ, x μ • Z ^ μ` with
ordinary monomial coefficients `x`. By the report its matrix is integral and unitriangular,
with entry `∏ j, S(μ j, λ j)` at `(λ, μ)` for the Stirling numbers `S` of the second kind.
Here it is `basis` inverted on the ordinary monomial sum, over a finite ring. -/
def fromMonomial (R : Type) [CommRing R] [Finite R] (h d : ℕ) :
    (Request h d → R) ≃ₗ[R] (Request h d → R) :=
  (LinearEquiv.ofBijective (ordinary R h d) ⟨ordinary_injective,
    (Finite.injective_iff_surjective_of_equiv (cardinality R h d)).mp ordinary_injective⟩).trans
    (basis R h d).symm

/-- The defining property of `fromMonomial`: its falling factorial coefficients describe the
polynomial with the given ordinary monomial coefficients. -/
theorem write_fromMonomial [Finite R] (x : Request h d → R) :
    write R h d (fromMonomial R h d x) =
      ∑ μ, x μ • monomial (Finsupp.equivFunOnFinite.symm μ.exp) 1 := by
  rw [← ordinary_apply]
  exact congrArg Subtype.val ((basis R h d).apply_symm_apply (ordinary R h d x))

/-- The conversion keeps the constant coefficient. -/
theorem fromMonomial_origin (x : Block h d b) :
    fromMonomial (ZMod (2 ^ b)) h d x (origin h d) = x (origin h d) := by
  have h0 : Finsupp.equivFunOnFinite.symm (origin h d).exp = 0 := Finsupp.ext fun _ => rfl
  rw [← constant (fromMonomial _ h d x), write_fromMonomial, ← ordinary_apply, eval_zero,
    constantCoeff_eq, ← h0, coeff_ordinary]

/-- The conversion fixes every constant. -/
theorem fromMonomial_single_origin [Finite R] (t : R) :
    fromMonomial R h d (Pi.single (origin h d) t) = Pi.single (origin h d) t := by
  change (basis R h d).symm (ordinary R h d _) = _
  rw [LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  change Fintype.linearCombination R _ _ = write R h d _
  have h0 : Finsupp.equivFunOnFinite.symm (origin h d).exp = 0 := Finsupp.ext fun _ => rfl
  rw [write, Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single, h0]
  simp [term, origin]

/-- The conversion carries the constant line onto itself. -/
theorem fromMonomial_mem_constant [Finite R] (x : Request h d → R) :
    fromMonomial R h d x ∈ (AddMonoidHom.single (fun _ : Request h d => R) (origin h d)).range ↔
      x ∈ (AddMonoidHom.single (fun _ : Request h d => R) (origin h d)).range := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, (fromMonomial R h d).injective ?_⟩
    rw [AddMonoidHom.single_apply, fromMonomial_single_origin, ← ht, AddMonoidHom.single_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨t, (fromMonomial_single_origin t).symm⟩

end
end SectionConjecture.LogBound.ShortTranslations
