import SectionConjecture.PartI.LocalPDOpenFinite

/-!
# The top degree on an open subgroup of `Π_v`

Inputs for `finrank_H4_twistOpen` (`LocalPDOpen.lean`, draft §5, splitglobal.tex l.331–334). Let
`k` be a finite extension of `ℚ_ℓ` over `K`, and `Π_v` the pullback of `Π` along
`G_k → G_K → G`.

* `compactSpace_outerPullback_localOuter`: `Π_v` is compact, as `G_k` is and `Δ` is
  topologically finitely generated (`OuterPullback.compactSpace`).

`nonempty_linearEquiv_H4_twistOpen`, `H⁴(U, ℚ_p(2)) ≅ H²(G_L, ℚ_p(1))` for `U` open in `Π_v`, is
in `LocalPDOpen.lean`, next to the trace of `Δ_U` it uses.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

omit [Fact p.Prime] in
/-- **The local group `Π_v` is compact**: it is the pullback of the outer action
`G_k → G_K → G → Out(Δ)`, which is continuous (`continuous_localOuter`), with `G_k` compact and
Hausdorff and `Δ` topologically finitely generated. -/
theorem compactSpace_outerPullback_localOuter (hF : IsCurveFunctionField K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p) :
    CompactSpace (OuterPullback (ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom))) := by
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  exact OuterPullback.compactSpace _ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF)
    (continuous_localOuter p π k ι hF hπ)

end Local

end SectionConjecture

end
