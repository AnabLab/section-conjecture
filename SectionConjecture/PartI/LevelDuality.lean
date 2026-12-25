import SectionConjecture.Standard.HochschildSerreCupEdge
import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.GeomKernelDuality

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

-- The statement keeps `[NumberField K]`, as reviewed in #1866, although the proof does not use it.
set_option linter.unusedSectionVars false in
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
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : T2Space (OuterPullback ρ) := OuterPullback.t2Space ρ hD
  have hc := center_geomProP_eq_bot hF hg p
  have := compactSpace_geomKernel ρ
  have := totallyDisconnectedSpace_geomKernel_of_center_eq_bot ρ hc
  have := infinite_geomKernel S p (ρ := ρ) hF hg
  have hG := isDemushkin_geomKernel S p (ρ := ρ) hF hg
  have hχ' := demushkinCharacter_geomKernel S p (ρ := ρ) hF hg
  have hH2 := exists_H2_equiv_zmod_act S p (ρ := ρ) hF (by omega) χ hπ (fun g ↦ hcyc g) m
  refine hH2.elim fun e he ↦ ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : R1Space (OuterPullback ρ) := T2Space.r1Space
  have : WeaklyLocallyCompactSpace (geomKernel ρ) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  have : LocallyCompactSpace (geomKernel ρ) := WeaklyLocallyCompactSpace.locallyCompactSpace
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LevelMod.continuousSMul p s (χ ^ 2) ⊤ m hρ
    (((continuous_pow 2).comp hχ).congr fun x ↦ (MonoidHom.pow_apply χ 2 x).symm) isOpen_univ
  have : Finite (LevelMod p s χ P m) := inferInstanceAs (Finite (Gamma ρ ⧸ P → ZMod (p ^ m)))
  have hM (x : LevelMod p s χ P m) : p ^ m • x = 0 := by
    funext y
    change p ^ m • (x y : ZMod (p ^ m)) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨levelTrace p s χ m e, levelTrace_conjH p s χ m e he, fun f ↦ ?_⟩
  exact existsUnique_cup_eq_of_bijective (G := geomKernel ρ) (levelDot p s χ P m)
    (fun x a b ↦ levelDot_smul p s χ P m (x : OuterPullback ρ) a b)
    (levelTwistEquiv p s χ m (demushkinCharacter hG)) (levelTwistEquiv_smul p s χ m hχ')
    (AddEquiv.ofBijective _ (levelDotDual_bijective p s χ P m (demushkinCharacter hG)))
    (levelDotDual_smul p s χ P m hχ') (levelDotDual_apply p s χ P m _)
    (hG.dualityMap1_zModTwist_bijective m _ hM) _ (levelTrace_bijective p s χ m hc e) f

end SectionConjecture
