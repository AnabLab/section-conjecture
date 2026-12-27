import SectionConjecture.LogBound.LocalSeries.Monomial

/-!
# A fixed coefficient of the composition

Trperiod 779–855. The coefficient formula for substitution gives a
finite sum for every output multi-index. Apply the chosen embedding
to that finite sum before multiplying by the input monomial.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSeries

noncomputable section

open InverseChart MvPowerSeries OAI.NumberTheory.Transcendence.PolyAction

variable {k K J T : Type} [Field k] [NormedField K]
  (ψ : k →+* K) (x : T → K) (f : MvPowerSeries J k) {u : J → MvPowerSeries T k}

/-- The double family obtained by expanding each substituted term. -/
def pair (u : J → MvPowerSeries T k) (p : (J →₀ ℕ) × (T →₀ ℕ)) : K :=
  ψ (coeff p.2 (term f u p.1)) * monoEval p.2 x

theorem finite_coeff (hu : HasSubst u) (e : T →₀ ℕ) :
    (fun d => coeff e (term f u d)).HasFiniteSupport := by
  simp only [term, coeff_C_mul, monoEval]
  exact coeff_subst_finite hu f e

theorem finite_column (hu : HasSubst u) (e : T →₀ ℕ) :
    (fun d => pair ψ x f u (d, e)).HasFiniteSupport := by
  refine (finite_coeff f hu e).subset ?_
  intro d hd
  change ψ (coeff e (term f u d)) * monoEval e x ≠ 0 at hd
  intro h
  exact hd (by rw [show coeff e (term f u d) = 0 from h, map_zero, zero_mul])

theorem column (hu : HasSubst u) (e : T →₀ ℕ) :
    HasSum (fun d => pair ψ x f u (d, e)) (ψ (coeff e (subst u f)) * monoEval e x) := by
  let g (d) := coeff e (term f u d)
  have hg : g.HasFiniteSupport := finite_coeff f hu e
  have he : coeff e (subst u f) = ∑ᶠ d, g d := by
    rw [coeff_subst hu]
    simp only [g, term, coeff_C_mul, monoEval, smul_eq_mul]
  let L := (AddMonoidHom.mulRight (monoEval e x)).comp ψ.toAddMonoidHom
  have hs := finite_column ψ x f hu e
  apply (summable_of_hasFiniteSupport hs).hasSum_iff.mpr
  rw [tsum_eq_finsum hs, he]
  exact (L.map_finsum hg).symm

end
end SectionConjecture.LogBound.LocalSeries
