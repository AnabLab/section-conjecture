import SectionConjecture.PartI.LocalPDOpenFinite

/-!
# The top degree on an open subgroup of `Π_v`

Inputs for `finrank_H4_twistOpen` (`LocalPDOpen.lean`, draft §5, splitglobal.tex l.331–334). Let
`k` be a finite extension of `ℚ_ℓ` over `K`, `Π_v` the pullback of `Π` along `G_k → G_K → G`, and
`U` an open subgroup of `Π_v`, with image `G_L = H_U` in `G_k`.

* `compactSpace_outerPullback_localOuter`: `Π_v` is compact, as `G_k` is and `Δ` is
  topologically finitely generated (`OuterPullback.compactSpace`).
* `nonempty_linearEquiv_H4_twistOpen` (`sorry`): `H⁴(U, ℚ_p(2)) ≅ H²(G_L, ℚ_p(1))`, by
  Hochschild–Serre for `U → G_L` and the trace of `Δ_U`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

section Local

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] {ρ : G →* ContinuousOut (GeomProP K F p)} (π : GK K F →* G)
  (k : Type) [Field k] [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (φ : Field.absoluteGaloisGroup k →* ℚ_[p]ˣ)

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

variable (ℓ : ℕ) [Fact ℓ.Prime] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]

set_option quotPrecheck false in
/-- The local outer action `G_k → G_K → G → Out(Δ)`. -/
local notation "ρv" => ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)

include ℓ in
/-- **Only bidegree `(2, 2)` occurs** (draft §5, splitglobal.tex l.331–334, "Only bidegree
`(2,2)` occurs, with geometric trace followed by the local invariant"). Let the curve have genus
`g ≥ 2`, let `φ` be the cyclotomic character of `G_k`, and let `U` be an open subgroup of
`Π_v`, with image `H_U = G_L` in `G_k` and geometric part `Δ_U = Δ ∩ U`. Then
`H⁴(U, ℚ_p(2)) ≅ H²(G_L, ℚ_p(1))`.

In the Hochschild–Serre spectral sequence `E₂^{ab} = H^a(L, H^b(Δ_U, ℚ_p(2))) ⇒ H^{a+b}(U, ℚ_p(2))`
of `1 → Δ_U → U → G_L → 1` the terms vanish for `a > 2` (`cd_p G_L = 2`) and for `b > 2`
(`Δ_U`, open in `Δ`, is a pro-`p` surface group, so `cd_p Δ_U = 2`). In total degree four only
`E₂^{2,2}` remains, and no differential meets it, so `H⁴(U, ℚ_p(2)) = H²(L, H²(Δ_U, ℚ_p(2)))`.
The trace `H²(Δ_U, ℚ_p(1)) ≅ ℚ_p` is `G_L`-equivariant (`Δ_U` is the geometric pro-`p`
fundamental group of a curve over `L`), and `Δ_U` acts trivially on `ℚ_p(1)`, so
`H²(Δ_U, ℚ_p(2)) ≅ ℚ_p(1)` as `G_L`-modules. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Theorem 2.4.1 (the spectral sequence) and Ch. III, §7 and §9 (pro-`p`
surface groups are Demushkin groups, the pro-`p` Poincaré groups of dimension 2); J.-P. Serre,
*Galois Cohomology*, Ch. II, §5.2–5.3 (`cd_p G_L = 2`); for `ℚ_p`-coefficients, U. Jannsen,
*Continuous étale cohomology*, Math. Ann. 280 (1988), 207–245, §2 and §3. Needs
further decomposition. -/
theorem nonempty_linearEquiv_H4_twistOpen (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hφ : ∀ σ, (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (U : Subgroup (OuterPullback ρv)) (hU : IsOpen (U : Set (OuterPullback ρv))) :
    Nonempty (continuousCohomology (2 + 2)
        (twistRep ((φ ^ 2).comp ((OuterPullback.proj ρv).comp U.subtype))
          (trivialRep ℚ_[p] ℚ_[p] U)) ≃ₗ[ℚ_[p]]
      continuousCohomology 2
        (twistRep ((φ ^ 1).comp (U.map (OuterPullback.proj ρv)).subtype)
          (trivialRep ℚ_[p] ℚ_[p] (U.map (OuterPullback.proj ρv))))) := by
  sorry

end Local

end SectionConjecture

end
