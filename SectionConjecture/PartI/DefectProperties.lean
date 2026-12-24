import SectionConjecture.PartI.Defect
import SectionConjecture.AbelianVarieties.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny

/-!
# Properties of the logarithmic defect `δ_p(B/K)` (draft §5)

The draft defines `δ_p(B/K)` at the start of §5 (splitglobal.tex l.58–64) and states: "This is
isogeny invariant, nonnegative and additive in products." The proof of Lemma 5.3 (`lem:kcost`,
l.506) also uses "`δ_p(F^∨/K) = δ_p(F/K)` by polarization and additivity"; a polarization is an
isogeny `F → F^∨`, so this is a case of isogeny invariance.

`defect` is independent of the origin chart and the logarithms (`defect_eq_of_chart`), so the
statements below allow any of them.
-/

noncomputable section

namespace SectionConjecture

open AV

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

/-- **`δ_p` is nonnegative** (draft §5, splitglobal.tex l.64). The logarithms of `B(K)` lie in
`∏_{v|p} Lie B(K_v)`, of `ℚ_p`-dimension `[K:ℚ] dim B`. -/
theorem defect_nonneg (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :
    0 ≤ defect p A O u := by
  sorry

/-- **`δ_p` is isogeny invariant** (draft §5, splitglobal.tex l.64). An isogeny induces an
isomorphism `A(K) ⊗ ℚ_p ≅ B(K) ⊗ ℚ_p` and an isomorphism on Lie algebras, compatible with the
logarithms. -/
theorem defect_eq_of_isIsogeny {A B : SAV.AbVar K} (f : A.toTC ⟶ B.toTC)
    (hf : TauCeti.AlgebraicGeometry.AbelianVariety.IsIsogeny f)
    (C : OriginChart A) (D : OriginChart B)
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ)) :
    defect p A C u = defect p B D v := by
  sorry

/-- **`δ_p` is additive in products** (draft §5, splitglobal.tex l.64). The points, the Lie
algebras and the logarithms of `A × B` are the products of those of `A` and `B`. -/
theorem defect_prod (A B : SAV.AbVar K) (C : OriginChart A) (D : OriginChart B)
    (W : OriginChart (A.prod B))
    (u : ∀ σ : K →+* ℂ_[p], C.Logarithm (EmbCp p σ))
    (v : ∀ σ : K →+* ℂ_[p], D.Logarithm (EmbCp p σ))
    (w : ∀ σ : K →+* ℂ_[p], W.Logarithm (EmbCp p σ)) :
    defect p (A.prod B) W w = defect p A C u + defect p B D v := by
  sorry

end SectionConjecture
