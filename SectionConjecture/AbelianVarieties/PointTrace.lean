import SectionConjecture.Foundations.CpExtensions
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Traces of points and potentially good reduction of `p`-rank zero (#715)

Draft §2, `intnorms.tex` l.35–36 and Lemma 2.2 (`lem:large`, l.88–102): "Use `Tr` also for
addition of conjugates in an abelian variety", and abelian varieties "with potentially good
reduction of `p`-rank zero". As in `Foundations/CpExtensions.lean`, `k` is embedded in `ℂ_p` and
finite extensions are subfields `L` of `ℂ_p`.

* `CpExt.pointTrace B L`: `Tr_{L/k} : B(L) → B(ℂ_p)`, `P ↦ ∑_σ σ(P)` over the `k`-embeddings
  `σ : L → ℂ_p`. The sum is fixed by `Gal(ℂ_p/k)` and so lies in `B(k)`, but that is a theorem,
  so the trace is defined with values in `B(ℂ_p)`.
* `CpExt.PotentiallyGoodPRankZero B`: some finite extension `E/k` in `ℂ_p` and a good model of
  `B_E` over `O_E` whose special fibre has `p`-rank zero.

Searched Mathlib, TauCeti and OAI: none has traces of points of abelian varieties or potentially
good reduction.
-/

noncomputable section

namespace SectionConjecture.CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- **The trace `Tr_{L/k}` of points** (draft §2 l.35–36): the sum of the conjugates `σ(P)` over
the `k`-embeddings `σ : L → ℂ_p`, as a point over `ℂ_p`. -/
def pointTrace (B : SAV.AbVar k) (L : IntermediateField k ℂ_[p]) :
    B.Point L →+ B.Point ℂ_[p] :=
  ∑ᶠ σ : L →ₐ[k] ℂ_[p], B.map σ

/-- **Potentially good reduction of `p`-rank zero** (draft §2 l.89): after a finite extension
`E/k` inside `ℂ_p`, `B` has a good model over `O_E` whose special fibre has `p`-rank zero. -/
def PotentiallyGoodPRankZero (B : SAV.AbVar k) : Prop :=
  ∃ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E)
    (𝒜 : (B.baseChange E).GoodModel (intSubring p E)), 𝒜.pRank p = 0

end SectionConjecture.CpExt
