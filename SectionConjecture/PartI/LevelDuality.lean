import SectionConjecture.Standard.HochschildSerreCupEdge
import SectionConjecture.PartI.SplitFactor

/-!
# Poincaré duality of the geometric group at a finite level

The cup product on `H¹(incl(Δ), ℤ/p^m[Γ/P](1))` through the coset dot product, followed by a
trace `H²(incl(Δ), ℤ/p^m(χ²)) → ℤ/p^m(χ)`, is a perfect pairing
(`exists_geomTrace_levelDot_perfect`, draft §5).
-/

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre

open scoped Semidirect

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}

/-- **Poincaré duality of `incl(Δ)` at level `m`** (draft §5, splitglobal.tex l.140–154 and
l.333–346). There is a trace `τ : H²(incl(Δ), ℤ/p^m(χ²)) → ℤ/p^m(χ)`, equivariant for the
conjugation action of `Π`, for which the pairing `(a, b) ↦ τ(a ⌣ b)` of
`H¹(incl(Δ), ℤ/p^m[Γ/P](1))` with itself, through the coset dot product (`levelDotPairing`), is
perfect: every homomorphism `H¹(incl(Δ), ℤ/p^m[Γ/P](1)) → ℤ/p^m(χ)` is `τ(· ⌣ b)` for a unique
`b`.

Geometrically this is curve duality: `incl(Δ)` is the pro-`p` fundamental group of the curve
over `K̄`, of genus `≥ 2`, its cohomology with `p`-power coefficients is étale cohomology
(l.140–149), and the cup product `H¹ × H¹ → H²` is, up to sign, the Weil pairing (l.153–154;
J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Chapter V, §2).

Route through results that are already proved:
* `incl(Δ) ≅ Δ` (`OuterPullback.incl_injective`, `Δ` has trivial center), and `Δ` is isomorphic
  to `SurfaceProP p g` (`nonempty_continuousMulEquiv_geomProP`). That is an infinite Demushkin group
  (`isDemushkin_presentedProP_demushkinWordNeTwo`, with `q = 0`), so its canonical character is
  trivial.
* Tate's duality at level `p^m` for Demushkin groups (TauCeti's
  `IsDemushkin.dualityMap1_zModTwist_bijective`; J.-P. Serre, *Structure de certains pro-p-groupes
  (d'après Demuškin)*, Séminaire Bourbaki exp. 252, §9), applied to the finite module
  `M = ℤ/p^m[Γ/P](1)`, which is killed by `p^m`: `H¹(Δ, M) × H¹(Δ, Hom(M, ℤ/p^m)) → H²(Δ, ℤ/p^m)`
  is perfect.
* As `Δ`-modules, the coset dot product identifies `M` with `Hom(M, ℤ/p^m)`: `Δ` permutes the
  cosets of `P` and acts trivially on the twist.
* `H²(Δ, ℤ/p^m) ≅ ℤ/p^m`, with `π₁(X)` acting through `χ⁻¹` (`exists_H2_equiv_zmod`, l.137–140).
  So `H²(incl(Δ), ℤ/p^m(χ²)) ≅ ℤ/p^m(χ)` equivariantly, by `hπ` and `hcyc`, and this is `τ`. -/
theorem exists_geomTrace_levelDot_perfect (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ) :
    ∃ τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
        LevelMod p s χ ⊤ m,
      (∀ (g : OuterPullback ρ) z,
        τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z) ∧
      ∀ f : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m)) →+
          LevelMod p s χ ⊤ m,
        ∃! b, ∀ a,
          τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) = f a := by
  sorry

end SectionConjecture
