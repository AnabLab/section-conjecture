import SectionConjecture.AbelianVarieties.NeronTate
import Mathlib.NumberTheory.Padics.Complex

/-!
# Masser's lower bound for the Néron–Tate height
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

/-- **Standard result.** Masser's lower bound. Let `F ⊆ ℂ_[p]` be a number field and
`A` an abelian variety over `F`, embedded in projective space by a closed immersion
`A → ℙ^σ_F` with homogeneous coordinates `s`, and let `q = AV.neronTate s` be the
quadratic part of the Néron–Tate height for this embedding. There are `c > 0` and `κ`
such that `q(P) ≥ c D^{-κ}` for every nontorsion point `P` defined over an extension of
`F` of degree `D`.

D. W. Masser, *Small values of the quadratic part of the Néron–Tate height on an abelian
variety*, Compositio Math. 53 (1984), 153–170 (main theorem, for the quadratic part of
the Néron–Tate height attached to a projective embedding, with `κ` depending only on
`dim A`). Sharper exponents: S. David, *Minorations de hauteurs sur les variétés
abéliennes*, Bull. Soc. Math. France 121 (1993).

Searched for a Lean proof (issue #99): Mathlib, TauCeti and openai/math have no lower
bound of this type for abelian varieties (TauCeti and the `heights` package treat
elliptic curves). openai/math has the canonical height on abelian varieties over `ℚ̄`
(`OAI.NumberTheory.Transcendence.Exponential.Heights`) and over a number field
(`OAI.NumberTheory.ShaAV.Metric.Height`), without a lower bound in terms of the degree. -/
theorem masser [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ, ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K]
      (y : A.Point K), ¬IsOfFinAddOrder y →
        c / (Module.finrank F K : ℝ) ^ κ ≤ AV.neronTate s (A.map K.val y) := by
  sorry

end SectionConjecture.Standard
