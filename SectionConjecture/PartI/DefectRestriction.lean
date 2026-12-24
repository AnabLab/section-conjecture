import SectionConjecture.PartI.Defect
import SectionConjecture.Foundations.WeilRestriction

/-!
# The defect of a Weil restriction (`eq:big`, layerfinite.tex l.114–118)

"By compatibility of Weil restriction with the simultaneous logarithm, we have
`δ_p(B_n^glob/ℚ) = δ_p(F_n/K)`." Here `B_n^glob = Res_{K/ℚ} F_n`. In the proof of Theorem 7.5
(`thm:cutoff`, layerfinite.tex l.228–238) this turns the defect bound of Theorem 5.1 over the
number field into the hypothesis of Proposition 7.4 (`prop:omit`) over `ℚ`, which
`logRankLE_of_defect` and `lt_dim_of_defect` (`PartI/DefectRank.lean`) state for abelian
varieties over `ℚ`. The proof of #595 (`exists_omissionLevels_of_nondegenerate`) uses it in this
way, over the field `E` of Lemma 8.2.
-/

noncomputable section

namespace SectionConjecture

open AV Weil

variable (p : ℕ) [Fact p.Prime]

/-- **The defect of a Weil restriction** (`eq:big`, layerfinite.tex l.114–118). For an abelian
variety `F` over a number field `E` and its Weil restriction `B = Res_{E/ℚ} F`,
`δ_p(B/ℚ) = δ_p(F/E)`, for any origin charts and local logarithms.

Proof sketch. `dim B = [E:ℚ] dim F`. By `Restriction.pointEquiv`, `B(ℂ_p) ≃ F(E ⊗_ℚ ℂ_p)`, and
`E ⊗_ℚ ℂ_p ≅ ∏_σ ℂ_p` over the embeddings `σ : E → ℂ_p`. So `B_{ℂ_p} ≅ ∏_σ F ⊗_{E,σ} ℂ_p`. In the
charts, the logarithm of `B` at the unique embedding of `ℚ` is carried by a `ℂ_p`-linear
isomorphism to the tuple of logarithms of `F` along the `σ` (`HasLog.exists_of_hom`,
`Foundations/LogHom.lean`, for the projections). Rational points correspond by
`Restriction.rationalEquiv`. Hence `ℒ_p(B/ℚ) ≅ ℒ_p(F/E)` over `ℚ_p`. -/
theorem defect_restriction {E : Type} [Field E] [NumberField E] (F : SAV.AbVar E)
    (W : Restriction ℚ E F) (O₀ : OriginChart W.abVar)
    (u₀ : ∀ σ : ℚ →+* ℂ_[p], O₀.Logarithm (EmbCp p σ)) (O : OriginChart F)
    (u : ∀ σ : E →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    defect p W.abVar O₀ u₀ = defect p F O u := by
  sorry

end SectionConjecture

end
