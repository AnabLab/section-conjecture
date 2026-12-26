import SectionConjecture.Standard.ClassFormation
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# `Ext` into a divisible module as cohomology of the internal hom

Let `G` be a profinite group, `A` a finite discrete `G`-module killed by `n`, and `B` a discrete
`G`-module on which multiplication by `n` is surjective. Then `Ext^q_ℤ(A, B) = 0` for `q ≥ 1`, so
`Ext^r_G(A, B)` is the cohomology `H^r(G, Hom(A, B))` of the internal hom
(J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter 0, Example 0.8). This file states
that identification as a goal (`exists_ext_equiv_internalHom`), together with its naturality in `B`
and its compatibility with Yoneda products. It is piece C-1 of the split of
`exists_ext_dual_ideles_equiv_cup` proposed on issue #2380.

## Main definitions

* `evalTopPairing`: the evaluation pairing `A × Hom(A, B) → B` of coefficient objects.
* `internalHomPostcomp`: the map `Hom(A, B) → Hom(A, B')` given by `f : B → B'`.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The evaluation pairing `A × Hom(A, B) → B`, `(a, φ) ↦ φ a`, of discrete `G`-modules. -/
noncomputable def evalTopPairing (A B : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction G B] :
    TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G (InternalHom G A B))
      (ofDiscreteModule ℤ G B) :=
  ofDiscreteModulePairing (InternalHom.evalPairing G).flip InternalHom.evalPairing_flip_equivariant

/-- The map `Hom(A, B) → Hom(A, B')` of internal homs given by an equivariant `f : B → B'`, as a
morphism of coefficient objects. -/
noncomputable def internalHomPostcomp (A : Type) [AddCommGroup A] [DistribMulAction G A]
    {B B' : Type} [AddCommGroup B] [DistribMulAction G B] [AddCommGroup B'] [DistribMulAction G B']
    (f : B →+[G] B') :
    ofDiscreteModule ℤ G (InternalHom G A B) ⟶ ofDiscreteModule ℤ G (InternalHom G A B') :=
  ofDiscreteModuleMap (InternalHom.postcomp G f (M := A)).toAddMonoidHom.toIntLinearMap
    fun g φ ↦ map_smul (InternalHom.postcomp G f (M := A)) g φ

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Standard result.** `Ext` into a module divisible by `n` from a finite module killed by `n`
is the cohomology of the internal hom. Let `G` be a profinite group, `c` a comparison of `Ext`
with continuous cohomology, `A` a finite discrete `G`-module with `n • A = 0`, and `f : B → B'` a
morphism of discrete `G`-modules on which multiplication by `n` is surjective. Then there are
isomorphisms `φ_r : Ext^r_G(A, B) ≃+ H^r(G, Hom(A, B))` and `φ'_r` for `B'` such that
* `φ'` and `φ` commute with `f` (`f_* ∘ φ = φ' ∘ f_*`);
* for `z ∈ Ext^s_G(ℤ, A)` and `w ∈ Ext^r_G(A, B)`, the Yoneda product `z ∘ w ∈ Ext^{r+s}_G(ℤ, B)`
  corresponds under `c` to the cup product of `φ_r w` and `c z`, in this order, through the
  evaluation pairing `Hom(A, B) × A → B`, and likewise for `B'`. With the opposite order the
  identity would need the sign `(-1)^{rs}`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter 0, Example 0.8
(the local-to-global spectral sequence `H^p(G, Ext^q_ℤ(A, B)) ⇒ Ext^{p+q}_G(A, B)` degenerates,
because `Ext^q_ℤ(A, B) = 0` for `q ≥ 1` when `B` is `n`-divisible and `nA = 0`), and Proposition
0.14 (a) for the compatibility with products, up to sign. Piece C-1 of the
split on issue #2380. Searched Mathlib, TauCeti and openai/math: none has `Ext` of discrete
modules compared with the cohomology of the internal hom. -/
theorem exists_ext_equiv_internalHom (c : ExtComparison G) (A B B' : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [Finite A] [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B] [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B'] (f : B →+[G] B') {n : ℕ}
    (hA : ∀ a : A, n • a = 0) (hB : ∀ b : B, ∃ b₀, n • b₀ = b)
    (hB' : ∀ b : B', ∃ b₀, n • b₀ = b) :
    ∃ (φ : ∀ r, Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r ≃+
        continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B)))
      (φ' : ∀ r, Ext (DiscreteMod.of G A) (DiscreteMod.of G B') r ≃+
        continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B'))),
      (∀ r (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r),
        φ' r (w.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero r)) =
          (ContinuousCohomology.coeffMap (internalHomPostcomp A f) r).hom (φ r w)) ∧
      (∀ s r (z : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G A) s)
        (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r),
        c.iso (r + s) B (z.comp w (add_comm s r)) =
          (evalTopPairing A B).flip.cup r s (φ r w) (c.iso s A z)) ∧
      ∀ s r (z : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G A) s)
        (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B') r),
        c.iso (r + s) B' (z.comp w (add_comm s r)) =
          (evalTopPairing A B').flip.cup r s (φ' r w) (c.iso s A z) := by
  sorry

end SectionConjecture.Standard
