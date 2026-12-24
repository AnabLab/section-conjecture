import OAI.AlgebraicGeometry.Picard.Homomorphisms.Verschiebung
import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes

/-!
# Verschiebung on the `p`-torsion of an abelian variety of `p`-rank zero

Draft §2, Lemma 2.2 (`intnorms.tex`, lines 113–126). For an abelian scheme `A` over a perfect
field `k` of characteristic `p`, `abelianFrobeniusTwist p k A` is the Frobenius twist `A^{(p)}`,
the base change along the absolute Frobenius of `Spec k`, and
`iterateVerschiebung p k n A : A^{(p^n)} ⟶ A` is the iterated Verschiebung
`V^n = V_A ∘ V_{A^{(p)}} ∘ ⋯ ∘ V_{A^{(p^(n-1))}}` (van der Geer–Moonen, *Abelian varieties*,
(5.21)).

* `exists_iterateVerschiebung_eq_one`: over an algebraically closed field, if `A` has no
  nonzero `k`-point of order `p`, then some `V^N` with `N ≥ 1` kills the `p`-torsion of
  `A^{(p^N)}`.

The draft uses the dual form of this result: `F^D` kills the `p`-torsion of the dual abelian
variety. By Cartier duality the two forms are equivalent.

Searched Mathlib, TauCeti and openai/math. openai/math constructs the relative Frobenius and the
Verschiebung of a smooth commutative group scheme over a perfect field, with `F ≫ V = [p]` and
`V ≫ F = [p]` (`Picard/Homomorphisms/Frobenius.lean`, `Verschiebung.lean`). It has finite
commutative group schemes given by Hopf algebras, with their Cartier duals
(`GroupSchemes/Cartier.lean`), and dual abelian schemes only as given data
(`Picard/Homomorphisms/Polarizations.lean`). It has no comparison of `A[p]` with the Cartier dual
of `Aᵗ[p]`, no `p`-rank, and no nilpotence of Verschiebung. Mathlib has Verschiebung only for
Witt vectors. TauCeti has the relative Frobenius of Weierstrass curves
(`AlgebraicGeometry/EllipticCurve/Isogeny/RelativeFrobenius/`), but no Verschiebung.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

section Twist

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The Frobenius twist `A^{(p)}` of an abelian scheme over `Spec k`: its base change along the
absolute Frobenius of `Spec k` (`Frobenius.Construction.frobeniusTwist`), with the induced group
structure. -/
abbrev abelianFrobeniusTwist (A : AbelianScheme (Spec (.of k))) : AbelianScheme (Spec (.of k)) where
  toOver := Frobenius.Construction.frobeniusTwist p Fact.out
    (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.toOver
  group := Group.Construction.frobeniusTwist_grp p Fact.out _ A.toOver
  commutative := inferInstanceAs (IsCommMonObj ((Over.pullback
    (Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k))
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)))).obj A.toOver))
  proper := inferInstanceAs (IsProper (Limits.pullback.snd A.toOver.hom _))
  smooth := inferInstanceAs (Smooth (Limits.pullback.snd A.toOver.hom _))
  connected := inferInstanceAs (GeometricallyConnected (Limits.pullback.snd A.toOver.hom _))

/-- The iterated Verschiebung `V^n = V_A ∘ V_{A^{(p)}} ∘ ⋯ ∘ V_{A^{(p^(n-1))}} : A^{(p^n)} → A`
(van der Geer–Moonen, *Abelian varieties*, (5.21)). -/
def iterateVerschiebung : (n : ℕ) → (A : AbelianScheme (Spec (.of k))) →
    ((abelianFrobeniusTwist p k)^[n] A).toOver ⟶ A.toOver
  | 0, _ => 𝟙 _
  | n + 1, A => iterateVerschiebung n (abelianFrobeniusTwist p k A) ≫
      Verschiebung.Construction.verschiebung p k A.toOver

end Twist

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

/-- **Standard result.** Verschiebung is nilpotent on the `p`-torsion of an abelian variety of
`p`-rank zero. Let `A` be an abelian variety over an algebraically closed field `k` of
characteristic `p` with no nonzero `k`-point of order `p`, that is, of `p`-rank `0`
(van der Geer–Moonen, *Abelian varieties*, (5.22)–(5.23)). Then for some `N ≥ 1` the iterated
Verschiebung `V^N : A^{(p^N)} → A` kills the `p`-torsion subgroup scheme of `A^{(p^N)}`, tested
here on points with values in every `k`-scheme `T`. Lemma 2.2 of the draft (`intnorms.tex`,
lines 113–122) uses the dual form: `F^D` kills the `p`-torsion of the dual abelian variety.

Proof, with references to van der Geer–Moonen: a polarization makes the dual `Aᵗ` isogenous to
`A`, so `Aᵗ` also has `p`-rank `0` ((5.22)). Over the algebraically closed field `k`, a finite
group scheme without nonzero `k`-points is connected ((4.45)), and `Aᵗ[p]` is the Cartier dual
of `A[p]` ((7.17)). Hence `A[p]` is local-local ((4.42)). The augmentation ideal `I` of the
connected group scheme `Aᵗ[p]`, of rank `p^n` ((4.47)), satisfies `I^(p^n) = 0`
(Exercise (4.4)(ii)), so `F^n` kills `Aᵗ[p]`. By (5.19)(ii) `V_{A[p]}` is the Cartier dual of
`F_{Aᵗ[p]}`, so `V^n` kills `A[p]`. Verschiebung commutes with the inclusion `A[p] ⊆ A` and
with Frobenius twists ((5.18), (5.21)). For the duality of `F` and `V` on abelian varieties see
also (7.34) and Mumford, *Abelian varieties*, §15 (cited at `intnorms.tex`, line 119). In
terms of the covariant Dieudonné module, `p`-rank `0` means `V^g D(A[p]) = 0`: R. Pries,
*A short guide to p-torsion of abelian varieties in characteristic p*, Contemp. Math. 463
(2008), §2.1–2.2.

The map `Verschiebung.Construction.verschiebung` of openai/math is the unique homomorphism `V`
with `F ≫ V = [p]` (`Verschiebung.Construction.exists_unique_verschiebung`), so it is the
Verschiebung of van der Geer–Moonen (5.18)–(5.20). Searched Mathlib, TauCeti and openai/math:
openai/math has `F`, `V` and `F ≫ V = [p]` for smooth commutative group schemes over a perfect
field, but no `p`-rank, no comparison of `A[p]` with the Cartier dual of `Aᵗ[p]`, and no
nilpotence of `V` (details in the module docstring). This needs further decomposition. -/
theorem exists_iterateVerschiebung_eq_one (A : AbelianScheme (Spec (.of k)))
    (hA : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, x ^ p = 1 → x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (.of k)))
      (y : T ⟶ ((abelianFrobeniusTwist p k)^[N] A).toOver),
      y ^ p = 1 → y ≫ iterateVerschiebung p k N A = 1 := by
  sorry

end SectionConjecture.Standard
