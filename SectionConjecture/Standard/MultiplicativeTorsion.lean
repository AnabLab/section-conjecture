import SectionConjecture.AbelianVarieties.FrobeniusFactorization
import SectionConjecture.AbelianVarieties.FrobeniusKernelDual.DualKernel
import SectionConjecture.Standard.DualTorsionPoints
import SectionConjecture.Standard.DiagonalizableCharacters
import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Diagonalizable

/-!
# The multiplicative part of the torsion of an abelian variety

Let `A` be an abelian variety over an algebraically closed field `k` of characteristic `p`, of
`p`-rank `f`: the group `A(k)[p]` has `p^f` elements. For every `n`, the multiplicative part of
the finite group scheme `A[p^n]` is `μ_{p^n}^f`. Here `μ_{p^n}^f` is the diagonalizable group
scheme `Spec k[(ℤ/p^n)^f]` of openai/math (`diagonalizableGroup`): its points over a
`k`-algebra `R` are the homomorphisms `(ℤ/p^n)^f → Rˣ`.

* `exists_isClosedImmersion_multiplicativeTorsion`: a homomorphism `μ_{p^n}^f → A` that is a
  closed immersion.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality
open FiniteLocallyFreeCoordinates.Construction (finiteLocallyFree_spec_iff)
open ParameterizedCharacterLines.Construction.KernelCharacters (cartierToPicard)
open PicardHomomorphism.Construction.KernelCharacters (cartierToPicard_isMonHom)
open PicardMonomorphism.Construction.KernelCharacters (cartierToPicard_mono)
open OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.OrdinaryBlocks.Construction
  (closedSubgroupOfFiniteMono)
open OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion.Construction
  (cartierDualGroupRepresentation)
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open AbelianSchemes.Construction (AbelianScheme)
open Diagonalizable.Construction (diagonalizableGroup)
open Kernel.Construction (kernelScheme kernelScheme_finiteLocallyFree)
open UnbundledDualData.Construction.UnbundledPicard (DualData)
open UnbundledDualGroupComparison.Construction.UnbundledPicard (dualPicardGroup_eq_given)

namespace SectionConjecture.Standard

-- Keep the category instance of the original statement after importing the Picard comparison.
attribute [local instance high] CategoryStruct.toQuiver
attribute [local instance] GroupDescent.Construction.groupHom_pow_isMonHom

open MultiplicativeTorsion

/-- The characters of the kernel of an isogeny embed into the dual. Restrict to the
diagonalizable factor given by the kernel points (`intnorms.tex`, lines 113–126). -/
private theorem exists_mono_diagonalizable_dual {k M : Type} [Field k] [IsAlgClosed k]
    [CommGroup M] [Finite M] (B : AbelianScheme (Spec (.of k))) (D : DualData B.toOver)
    (q : B.toOver ⟶ B.toOver) [IsMonHom q] [IsFinite q.left] [Flat q.left] [Surjective q.left]
    (i : (Over.mk (𝟙 (Spec (.of k))) ⟶ kernelScheme q) ≃* M) :
    ∃ u : diagonalizableGroup k M ⟶ D.abelian, IsMonHom u ∧ Mono u := by
  have : IsLocallyNoetherian B.toOver.left := LocallyOfFiniteType.isLocallyNoetherian B.toOver.hom
  have h := kernelScheme_finiteLocallyFree q ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFinite (kernelScheme q).hom := h.1
  have : Flat (kernelScheme q).hom := h.2.1
  have : LocallyOfFinitePresentation (kernelScheme q).hom := h.2.2
  let H := Grp.mk (kernelScheme q)
  let C := cartierDualGroupRepresentation (Spec (.of k)) H
  obtain ⟨j, r, hj⟩ := exists_split_diagonalizable k M H i
  have hjmono : Mono j.hom.hom := mono_of_mono_fac (congrArg (fun t => t.hom.hom) hj)
  let v : diagonalizableGroup k M ⟶ C.dual.X := j.hom.hom
  have : IsMonHom v := j.hom.isMonHom_hom
  have : Mono v := hjmono
  let u : C.dual.X ⟶ D.abelian := cartierToPicard q D C
  have : Mono u := cartierToPicard_mono q D C
  have hu := cartierToPicard_isMonHom q D C
  rw [dualPicardGroup_eq_given D] at hu
  have : IsMonHom u := hu
  exact ⟨v ≫ u, inferInstance, inferInstance⟩

/-- The diagonalizable factor is finite over the base, so its monomorphism into the
abelian variety is a closed immersion (`splitlocal.tex`, lines 197–199). -/
private theorem isClosedImmersion_diagonalizable_mono {k M : Type} [Field k]
    [CommGroup M] [Finite M] {A : AbelianScheme (Spec (.of k))}
    (u : diagonalizableGroup k M ⟶ A.toOver) [Mono u] : IsClosedImmersion u.left := by
  have : IsFinite (diagonalizableGroup k M).hom :=
    ((finiteLocallyFree_spec_iff k (MonoidAlgebra k M)).mpr ⟨inferInstance, inferInstance⟩).1
  exact closedSubgroupOfFiniteMono u

/-- **Standard result.** The multiplicative part of the `p^n`-torsion of an abelian variety. Let
`A` be an abelian variety over an algebraically closed field `k` of characteristic `p` whose group
`A(k)[p]` of points of order dividing `p` has `p^f` elements, so `A` has `p`-rank `f`. Then for
every `n`, the diagonalizable group scheme `μ_{p^n}^f = Spec k[(ℤ/p^n)^f]` is a closed subgroup
scheme of `A`: some homomorphism `μ_{p^n}^f → A` is a closed immersion.

Proof: the dual abelian variety `Aᵗ` is isogenous to `A`, so it has the same `p`-rank
(G. van der Geer and B. Moonen, *Abelian varieties*, (5.22)–(5.23)), and `Aᵗ[p^n](k)` is
`(ℤ/p^n)^f`. Over the perfect field `k`, the finite group scheme `Aᵗ[p^n]` is the product of
its connected part and its étale part, which is the constant group `(ℤ/p^n)^f` (ibid., (4.45)).
The Cartier dual of `Aᵗ[p^n]` is `A[p^n]` (ibid., (7.5) and (7.17); D. Mumford,
*Abelian varieties*, §15, Theorem 1), and the Cartier dual of `(ℤ/p^n)^f` is `μ_{p^n}^f`. So
`μ_{p^n}^f` is a direct factor of `A[p^n]`, a closed subgroup scheme of `A`. The draft uses this
for "the dual Frobenius bound implies `p`-rank zero" (`splitlocal.tex`, lines 197–199) with
the kernel criterion of Lemma 2.2 (`intnorms.tex`, lines 113–126).

In Lean, `exists_dual_with_torsion` gives a dual `B` with `Bᵗ ≅ A` and computes `B[p^n](k)`.
Then `exists_split_diagonalizable` splits `μ_{p^n}^f` off the Cartier dual of `B[p^n]`.
Character descent in openai/math (`cartierToPicard`) embeds this Cartier dual into `Bᵗ`.
The composite is a closed immersion since its source is finite and `A` is separated. -/
theorem exists_isClosedImmersion_multiplicativeTorsion (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [IsAlgClosed k] [CharP k p] (A : AbelianScheme (Spec (.of k))) (f : ℕ)
    (hf : Nat.card {x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // x ^ p = 1} = p ^ f) (n : ℕ) :
    ∃ e : diagonalizableGroup k (Multiplicative (Fin f → ZMod (p ^ n))) ⟶ A.toOver,
      IsMonHom e ∧ IsClosedImmersion e.left := by
  obtain ⟨B, D, e, he, ⟨i⟩⟩ := exists_dual_with_torsion p A f hf n
  have hn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have := AV.isFinite_id_pow_left B (p ^ n) hn
  obtain ⟨hs, hflat⟩ := AV.surjective_flat_id_pow_left B (p ^ n) hn
  obtain ⟨u, hu, hm⟩ := exists_mono_diagonalizable_dual B D ((𝟙 B.toOver) ^ (p ^ n)) i
  exact ⟨u ≫ e.hom, inferInstance, isClosedImmersion_diagonalizable_mono (u ≫ e.hom)⟩

end SectionConjecture.Standard
