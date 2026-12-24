import SectionConjecture.Standard.GlobalGaloisCohomology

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

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies for inverse limits,
`lim¹` and Mittag-Leffler conditions in continuous cohomology: TauCeti's continuous cohomology
(`RepresentationTheory/Homological/ContCohomology/`) handles discrete coefficients and filtered
colimits only, and no dependency compares the cohomology of an inverse limit with the limit of
the cohomologies.
-/

namespace SectionConjecture.Standard

open CategoryTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- **Standard result.** Let `G` be a profinite group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. Then every compatible system of classes
`w_m ∈ Hⁿ(G, Y_m)` is the image of a class of `Hⁿ(G, X)`. J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2 (the exact sequence
`0 → lim¹ Hⁿ⁻¹(G, Y_m) → Hⁿ(G, X) → lim Hⁿ(G, Y_m) → 0` of continuous cochain cohomology); see
also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Ch. II, §7. -/
theorem exists_map_eq_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (w : ∀ m, continuousCohomology n (Y m))
    (hw : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (t m) n (w (m + 1)) = w m) :
    ∃ z : continuousCohomology n X,
      ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) n z = w m := by
  sorry

/-- **Standard result.** Let `G` be a profinite group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. If the groups `Hⁿ(G, Y_m)` are finite, then a class of
`Hⁿ⁺¹(G, X)` whose images in all the `Hⁿ⁺¹(G, Y_m)` vanish is zero: the kernel is
`lim¹ Hⁿ(G, Y_m)`, which vanishes for a tower of finite groups. J. Tate, *Relations between `K₂`
and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2; see also
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Ch. II, §7. -/
theorem eq_zero_of_map_eq_zero_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (hfin : ∀ m, Finite (continuousCohomology n (Y m)))
    (z : continuousCohomology (n + 1) X)
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) (n + 1) z = 0) :
    z = 0 := by
  sorry

end SectionConjecture.Standard
