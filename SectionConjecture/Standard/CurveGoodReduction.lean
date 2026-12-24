import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.PartI.CyclotomicGalS
import SectionConjecture.PartI.MetroLevels

/-!
# Good reduction of a curve at almost all places

A smooth projective curve over a number field spreads out to a smooth proper model over
`𝓞_K[1/N]` for some `N`, so it has good reduction at every place not above `N`. The choice of
`p` in §5 (`splitglobal.tex` l.24–34) only uses primes of good reduction.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** A smooth projective geometrically integral curve `X` over a number
field `K` has good reduction at all places of `K` above all but finitely many primes `p`: there
is a finite set `S` of primes such that for `p ∉ S`, at the place of every embedding
`σ : K → ℂ_p`, `X` has a smooth proper model with geometrically connected fibres.
Spread `X` out to a smooth proper scheme over `𝓞_K[1/N]` with geometrically connected fibres,
then base change it to the valuation ring of each place not above `N`.
EGA IV₃, Théorème 8.8.2 and Théorème 8.10.5 (spreading out, properness), EGA IV₄,
Proposition 17.7.8 (smoothness), and EGA IV₃, Théorème 12.2.4 (geometric connectedness of the
fibres); see also B. Poonen, *Rational points on varieties*, AMS, 2017, §3.2 and Appendix C. -/
theorem _root_.SectionConjecture.SmoothProjCurve.exists_finset_hasGoodReduction_placeSubring
    {K : Type} [Field K] [NumberField K] (X : SmoothProjCurve K) :
    ∃ S : Finset ℕ, ∀ p ∉ S, ∀ hp : p.Prime, haveI := Fact.mk hp;
      ∀ σ : K →+* ℂ_[p], X.HasGoodReduction (placeSubring p σ) := by
  obtain ⟨S, hS⟩ := X.exists_finset_hasGoodReduction
  refine ⟨S, fun p hpS hp ↦ ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  intro σ
  let : Algebra K ℂ_[p] := σ.toAlgebra
  apply hS
  change ringChar (IsLocalRing.ResidueField
    ((PadicComplexInt p).comap (algebraMap K ℂ_[p]))) ∉ S
  have := MetroLevels.charP_residueField (p := p)
  rwa [ringChar_residueField_comap, ringChar.eq _ p]

end SectionConjecture.Standard
