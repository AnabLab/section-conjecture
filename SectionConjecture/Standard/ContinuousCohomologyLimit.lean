import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import SectionConjecture.Standard.ContinuousCohomologyTower
import SectionConjecture.Standard.GlobalGaloisCohomology
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Continuous cohomology of an inverse limit of finite modules

Let `G` be a profinite group and `X = lim_m Y_m` the inverse limit of a tower
`⋯ → Y_{m+1} → Y_m → ⋯ → Y_0` of finite discrete `G`-modules with surjective transition maps,
with the inverse limit topology. For continuous cochains there is an exact sequence

```text
0 → lim¹_m Hⁿ(G, Y_m) → Hⁿ⁺¹(G, X) → lim_m Hⁿ⁺¹(G, Y_m) → 0.
```

So the map to the compatible systems is always onto, and it is injective when the groups
`Hⁿ(G, Y_m)` are finite, since `lim¹` of a tower of finite groups vanishes. The draft uses this
in §5 to pass from the finite levels `ℤ/p^m[T_n](1)` to `ℤ_p[T_n](1)` ("All the systems of
finite coefficients in the computations have finite cohomology at each level, hence zero derived
inverse-limit term", splitglobal.tex l.124–129).

The inverse limit is given by morphisms `π m : X ⟶ Y m` with `π (m + 1) ≫ t m = π m`, such that
`x ↦ (π m x)_m` is a topological embedding of `X` onto the compatible families. Cohomology is
Mathlib's `continuousCohomology`.

The proof is at the level of homogeneous cochains, whose degree-`i` term is the invariants of
the iterated coinduced module `C(G, C(G, …, X))`. The generic tower lemmas are in
`Standard/ContinuousCohomologyTower.lean`.

* `CohomologyLimit.IsLimTower` axiomatises a tower of cochain complexes with degreewise
  surjective transition maps whose inverse limit is `K` in every degree. For it,
  `IsLimTower.exists_homologyMap_eq` builds compatible cocycles inductively (lift the
  primitive of the defect and correct the cocycle), and
  `IsLimTower.eq_zero_of_homologyMap_eq_zero` takes a point of the inverse limit of the finite
  sets of primitives modulo coboundaries (`nonempty_sections_of_finite_inverse_system`), lifts it
  to compatible primitives and passes to the limit. This is the vanishing of `lim¹` of a tower of
  finite groups.
* `CohomologyLimit.isLimTower` checks these conditions for the cochains of `X` and the `Y m`.
  An invariant cochain `F` satisfies `F x = x • F 1`, so it is lifted by lifting `F 1` through a
  section, which is continuous since the levels are discrete (`cochainsMap_surjective`). The limit
  of compatible cochains is taken pointwise; it is continuous because `X` embeds in `∏ Y m`, by
  the exponential law for the compact group `G` (`continuous_of_rmap`).
-/

namespace SectionConjecture.Standard

open CategoryTheory

namespace CohomologyLimit

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

attribute [local instance] TopRep.distribMulAction

omit [CompactSpace G] in
/-- A finite discrete representation is smooth discrete. -/
theorem isSmoothDiscrete {Y : TopRep.{0} ℤ G} (hY : IsFiniteDiscreteRep Y) :
    TauCeti.IsSmoothDiscrete ℤ Y :=
  have := hY.discrete
  (TauCeti.isSmoothDiscrete_iff_continuousSMul Y).2 ⟨by
    simpa only [TopRep.distribMulAction_smul] using hY.continuous_action⟩

/-- **Lifting cochains.** Over a compact group, the map on homogeneous cochains induced by a
surjection of finite discrete representations is surjective. An invariant `F` is determined by
`F 1` through `F x = x • F 1`; lift `F 1` and spread the lift out by the action. -/
theorem cochainsMap_surjective {Y Y' : TopRep.{0} ℤ G} (hY : IsFiniteDiscreteRep Y)
    (hY' : IsFiniteDiscreteRep Y') (t : Y' ⟶ Y) (ht : Function.Surjective t.hom) (i : ℕ) :
    Function.Surjective
      ((_root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) t).f i).hom :=
  cochainsMap_surjective_of_isSmoothDiscrete (isSmoothDiscrete hY) (isSmoothDiscrete hY') t ht i

/-- The homogeneous cochains of `X` are the inverse limit of those of the `Y m`. -/
theorem isLimTower (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) →
      ∃ x : X, ∀ m, (π m).hom x = y m) :
    IsLimTower (K := TopRep.homogeneousCochains X)
      (L := fun m ↦ TopRep.homogeneousCochains (Y m))
      (fun m ↦ _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (π m))
      (fun m ↦ _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (t m)) :=
  isLimTower_of_isSmoothDiscrete X Y (fun m ↦ isSmoothDiscrete (hY m)) π t ht hπ hX hXs

end Cochains

end CohomologyLimit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Let `G` be a compact group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. Then every compatible system of classes
`w_m ∈ Hⁿ(G, Y_m)` is the image of a class of `Hⁿ(G, X)`. J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2 (the exact sequence
`0 → lim¹ Hⁿ⁻¹(G, Y_m) → Hⁿ(G, X) → lim Hⁿ(G, Y_m) → 0` of continuous cochain cohomology); see
also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Ch. II, §7. The proof is at the cochain level, see the module docstring. -/
theorem exists_map_eq_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (w : ∀ m, continuousCohomology n (Y m))
    (hw : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (t m) n (w (m + 1)) = w m) :
    ∃ z : continuousCohomology n X,
      ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) n z = w m := by
  exact (CohomologyLimit.isLimTower X Y hY π t ht hπ hX hXs).exists_homologyMap_eq n w hw

/-- Let `G` be a compact group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. If the groups `Hⁿ(G, Y_m)` are finite, then a class of
`Hⁿ⁺¹(G, X)` whose images in all the `Hⁿ⁺¹(G, Y_m)` vanish is zero: the kernel is
`lim¹ Hⁿ(G, Y_m)`, which vanishes for a tower of finite groups. J. Tate, *Relations between `K₂`
and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2; see also
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Ch. II, §7. The proof is at the cochain level, see the module docstring. -/
theorem eq_zero_of_map_eq_zero_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (hfin : ∀ m, Finite (continuousCohomology n (Y m)))
    (z : continuousCohomology (n + 1) X)
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) (n + 1) z = 0) :
    z = 0 := by
  exact (CohomologyLimit.isLimTower X Y hY π t ht hπ hX hXs).eq_zero_of_homologyMap_eq_zero n
    hfin z hz

end SectionConjecture.Standard
