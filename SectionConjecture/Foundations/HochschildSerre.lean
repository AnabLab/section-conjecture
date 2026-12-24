import TauCeti.RepresentationTheory.Homological.ContCohomology.ComparisonDegreeTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression

/-!
# The Hochschild–Serre sequence in low degrees

Let `N` be a closed normal subgroup of a profinite group `G` and `M` a discrete `G`-module. The
Hochschild–Serre spectral sequence `E₂^{pq} = H^p(G ⧸ N, H^q(N, M)) ⇒ H^{p+q}(G, M)` gives in low
degrees the exact sequence

```text
0 → H¹(G ⧸ N, M ^ N) → H¹(G, M) → H¹(N, M)^G → H²(G ⧸ N, M ^ N) → H²(G, M)₁
  → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N),
```

where `H²(G, M)₁` is the kernel of restriction `H²(G, M) → H²(N, M)`. The draft uses it in §5 for
the extension `1 → Δ → Π → G_{K,S} → 1` (step HS of the plan of `metrotower`, for step G3,
`manuscript/splitglobal.tex` l.156–172). The classes `c_n ∈ H¹(G_{K,S}, T_pJ_n)` of
(eq:metroclasses) are the images of classes of geometric degree zero, that is of classes in
`H²(Π, M)₁`, under the map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`; this map is onto because
`H³(G_{K,S}, ℤ_p(1))` vanishes for odd `p`.

## What TauCeti provides

TauCeti proves the first five terms, exact at every node, on its explicit model of continuous
cochains, for `G` profinite, `N` closed normal and `M` discrete:

* `TauCeti.ContCohomology.explicitInfl1_injective` and `explicitInfRes_exact`
  (`ContCohomology/Inflation/Basic.lean`);
* `TauCeti.ContCohomology.explicitRes1_mem_conjInvariants` (`ContCohomology/FiveTerm.lean`);
* `TauCeti.ContCohomology.transgression`, `fiveTerm_exact_H1N` and `fiveTerm_exact_H2Q`
  (`ContCohomology/Transgression.lean`).

Its comparison isomorphisms identify the explicit `H¹` and `H²` with Mathlib's
`continuousCohomology` of `TauCeti.ofDiscreteModule ℤ G M`, compatibly with inflation and
restriction (`ContCohomology/CohomologyComparison.lean`, `ContCohomology/Inflation/Comparison.lean`,
`ContCohomology/ComparisonDegreeTwo.lean`). This file transports the five-term sequence to
`continuousCohomology` along them. TauCeti has nothing beyond `H²(G ⧸ N, M ^ N) → H²(G, M)`.

## What is stated here

The map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`, its exactness and its naturality in the coefficients
are stated as `exists_edge`, a theorem with `sorry` (a goal). The module `H¹(N, M)` enters through
a discrete `G ⧸ N`-module `V` with an equivariant identification `H¹(N, M) ≃ V`
(`EdgeCoefficients`), which is how G3 applies it: there `V` comes from G2 (eq:metrogeo).

The coefficients `ℤ_p[T_n](1)` of G3 are compact, not discrete. The draft passes to them from the
finite levels `ℤ/p^m[T_n](1)`, whose cohomology is finite, so that the derived inverse limits
vanish (l.124–129); that passage is not part of this file.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
  2008, Prop. 1.6.7 (the five-term sequence) and Thm. 2.4.1 (the spectral sequence).
* G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
  (1953), 110–134 (the low-degree exact sequence of the spectral sequence).
* K. Dekimpe, M. Hartl and S. Wauters, *A seven-term exact sequence for the cohomology of a
  group extension*, J. Algebra 369 (2012), 70–95.
-/

namespace SectionConjecture.Foundations.HochschildSerre

open CategoryTheory TauCeti TauCeti.ContCohomology

section Maps

variable (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- Inflation `Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)` for a discrete `G`-module `M`, with the explicit
fixed-point module `M ^ N` as a discrete `G ⧸ N`-module: TauCeti's canonical inflation
precomposed with its coefficient dictionary `ofDiscreteModuleQuotient`. -/
noncomputable def inflation (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  ContinuousCohomology.coeffMap (ofDiscreteModuleQuotient G M N) n ≫
    ContinuousCohomology.infl N (ofDiscreteModule ℤ G M) n

/-- Restriction `Hⁿ(G, M) → Hⁿ(N, M)` to the subgroup `N`. -/
noncomputable def restriction (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G M) ⟶
      continuousCohomology n (ofDiscreteModule ℤ N M) :=
  ContinuousCohomology.res N (ofDiscreteModule ℤ G M) n

/-- The action of `g ∈ G` on `H¹(N, M)`: the map induced by the inverse conjugation
`n ↦ g⁻¹ n g` of `N` and the action `m ↦ g • m` on coefficients. On cocycles it is
`c ↦ (n ↦ g • c (g⁻¹ n g))`, TauCeti's `explicitConj1`. -/
noncomputable def conj (g : G) :
    continuousCohomology 1 (ofDiscreteModule ℤ N M) ⟶
      continuousCohomology 1 (ofDiscreteModule ℤ N M) :=
  _root_.ContinuousCohomology.map (N.inverseConjugationHom g)
    (ofDiscreteModulePair ((N.inverseConjugationHom g : N →ₜ* N) : N →* N)
      (DistribSMul.toAddMonoidHom M g).toIntLinearMap
      fun n m ↦ inverseConjugationHom_smul N g n m) 1

/-- The subgroup `H¹(N, M)^G` of classes fixed by every `conj g`. -/
def invariants : AddSubgroup (continuousCohomology 1 (ofDiscreteModule ℤ N M)) where
  carrier := {x | ∀ g : G, conj G M N g x = x}
  zero_mem' g := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  neg_mem' {x} hx g := by rw [map_neg, hx g]

/-- The kernel `H²(G, M)₁` of restriction `H²(G, M) → H²(N, M)`. -/
def restrictionKernel : AddSubgroup (continuousCohomology 2 (ofDiscreteModule ℤ G M)) where
  carrier := {x | restriction G M N 2 x = 0}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change restriction G M N 2 (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change restriction G M N 2 (-x) = 0
    rw [map_neg, hx, neg_zero]

end Maps

section Transport

variable (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- Inflation in degree one is explicit inflation. -/
theorem inflation_one_apply (y : H1 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    inflation G M N 1 (explicitH1AddEquivContinuousCohomology _ _ y) =
      explicitH1AddEquivContinuousCohomology G M (explicitInfl1 G M N y) := by
  rw [inflation, ConcreteCategory.comp_apply]
  exact explicitIso_infl G M N y

/-- Inflation in degree two is explicit inflation. -/
theorem inflation_two_apply (y : H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    inflation G M N 2 (explicitH2AddEquivContinuousCohomology _ _ y) =
      explicitH2AddEquivContinuousCohomology G M (explicitInfl2 G M N y) := by
  rw [inflation, ConcreteCategory.comp_apply]
  exact explicitIso_infl2 G M N y

omit [CompactSpace G] in
/-- The action `conj g` is explicit conjugation. -/
theorem conj_apply (g : G) (x : H1 N M) :
    conj G M N g (explicitH1AddEquivContinuousCohomology N M x) =
      explicitH1AddEquivContinuousCohomology N M (explicitConj1 N g x) :=
  explicitH1AddEquivContinuousCohomology_map N M N M _ _ (inverseConjugationHom_smul N g) x

omit [CompactSpace G] in
/-- A class lies in `invariants` exactly when its explicit class is conjugation-invariant. -/
theorem mem_invariants_iff (x : H1 N M) :
    explicitH1AddEquivContinuousCohomology N M x ∈ invariants G M N ↔
      x ∈ H1ConjInvariants G M N := by
  change (∀ g : G, _ = _) ↔ ∀ g : G, _ = _
  simp only [conj_apply, EmbeddingLike.apply_eq_iff_eq]

variable [CompactSpace N]

omit [N.Normal] in
/-- Restriction in degree one is explicit restriction. -/
theorem restriction_one_apply (x : H1 G M) :
    restriction G M N 1 (explicitH1AddEquivContinuousCohomology G M x) =
      explicitH1AddEquivContinuousCohomology N M (explicitRes1 G M N x) :=
  explicitIso_res G M N x

omit [N.Normal] in
/-- Restriction in degree two is explicit restriction. -/
theorem restriction_two_apply (x : H2 G M) :
    restriction G M N 2 (explicitH2AddEquivContinuousCohomology G M x) =
      explicitH2AddEquivContinuousCohomology N M (explicitRes2 G M N x) :=
  explicitIso_res2 G M N x

end Transport

section FiveTerm

variable (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] (N : Subgroup G) [N.Normal]

/-- **Five-term sequence, at `H¹(G ⧸ N, M ^ N)`.** Inflation in degree one is injective
(NSW Prop. 1.6.7). -/
theorem inflation_one_injective : Function.Injective (inflation G M N 1) := by
  intro a b h
  obtain ⟨y, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective a
  obtain ⟨y', rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective b
  rw [inflation_one_apply, inflation_one_apply, EmbeddingLike.apply_eq_iff_eq] at h
  rw [explicitInfl1_injective G M N h]

variable [CompactSpace N]

/-- **Five-term sequence, at `H¹(G, M)`.** A class restricts to zero on `N` exactly when it is
inflated from `G ⧸ N` (NSW Prop. 1.6.7). -/
theorem restriction_one_eq_zero_iff (x : continuousCohomology 1 (ofDiscreteModule ℤ G M)) :
    restriction G M N 1 x = 0 ↔ ∃ y, inflation G M N 1 y = x := by
  obtain ⟨x, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective x
  rw [restriction_one_apply, AddEquivClass.map_eq_zero_iff, ← AddMonoidHom.mem_ker,
    ← explicitInfRes_exact]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, inflation_one_apply G M N y⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective y
    rw [inflation_one_apply, EmbeddingLike.apply_eq_iff_eq] at hy
    exact ⟨y, hy⟩

/-- Restriction in degree one lands in `H¹(N, M)^G`. -/
theorem restriction_one_mem_invariants (x : continuousCohomology 1 (ofDiscreteModule ℤ G M)) :
    restriction G M N 1 x ∈ invariants G M N := by
  obtain ⟨x, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective x
  rw [restriction_one_apply, mem_invariants_iff]
  exact explicitRes1_mem_conjInvariants G M N x

variable [TotallyDisconnectedSpace G]

/-- An invariant canonical class, read as a conjugation-invariant explicit class. -/
noncomputable def invariantsToExplicit : invariants G M N →+ H1ConjInvariants G M N :=
  ((explicitH1AddEquivContinuousCohomology N M).symm.toAddMonoidHom.comp
      (invariants G M N).subtype).codRestrict _ fun x ↦ by
    rw [← mem_invariants_iff]
    simp

/-- **The transgression** `H¹(N, M)^G → H²(G ⧸ N, M ^ N)`, TauCeti's `transgression` read
through the comparison isomorphisms. -/
noncomputable def transgression (hN : IsClosed (N : Set G)) :
    invariants G M N →+
      continuousCohomology 2 (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M)) :=
  (explicitH2AddEquivContinuousCohomology _ _).toAddMonoidHom.comp
    ((ContCohomology.transgression G M N hN).comp (invariantsToExplicit G M N))

/-- **Five-term sequence, at `H¹(N, M)^G`.** An invariant class has zero transgression exactly
when it is a restriction (NSW Prop. 1.6.7). -/
theorem transgression_eq_zero_iff (hN : IsClosed (N : Set G)) (y : invariants G M N) :
    transgression G M N hN y = 0 ↔ ∃ x, restriction G M N 1 x = y := by
  rw [transgression, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquivClass.map_eq_zero_iff, ← AddMonoidHom.mem_ker,
    ← fiveTerm_exact_H1N]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨explicitH1AddEquivContinuousCohomology G M x, ?_⟩
    rw [restriction_one_apply, ← coe_explicitResConj1, hx]
    simp [invariantsToExplicit]
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (explicitH1AddEquivContinuousCohomology _ _).surjective x
    refine ⟨x, Subtype.ext ?_⟩
    rw [coe_explicitResConj1]
    simp [invariantsToExplicit, ← hx, restriction_one_apply]

omit [CompactSpace N] in
/-- **Five-term sequence, at `H²(G ⧸ N, M ^ N)`.** A class inflates to zero in `H²(G, M)` exactly
when it is a transgression (NSW Prop. 1.6.7). -/
theorem inflation_two_eq_zero_iff (hN : IsClosed (N : Set G))
    (z : continuousCohomology 2 (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))) :
    inflation G M N 2 z = 0 ↔ ∃ y, transgression G M N hN y = z := by
  obtain ⟨z, rfl⟩ := (explicitH2AddEquivContinuousCohomology _ _).surjective z
  rw [inflation_two_apply, AddEquivClass.map_eq_zero_iff, ← AddMonoidHom.mem_ker,
    ← fiveTerm_exact_H2Q G M N hN]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨explicitH1AddEquivContinuousCohomology N M y, (mem_invariants_iff G M N _).2 y.2⟩,
      ?_⟩
    simp [transgression, invariantsToExplicit]
  · rintro ⟨y, hy⟩
    rw [transgression, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, EmbeddingLike.apply_eq_iff_eq] at hy
    exact ⟨_, hy⟩

end FiveTerm

section Edge

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal]

/-- Coefficients for the map `H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))`: a discrete `G`-module `M`, a
discrete `G ⧸ N`-module `V`, and an identification of `H¹(N, M)` with `V` that carries the
action `conj` of `G` to the action of `G ⧸ N` on `V`. -/
structure EdgeCoefficients where
  /-- the coefficient module over `G` -/
  M : Type
  [addCommGroupM : AddCommGroup M]
  [topologicalSpaceM : TopologicalSpace M]
  [discreteTopologyM : DiscreteTopology M]
  [distribMulActionM : DistribMulAction G M]
  [continuousSMulM : ContinuousSMul G M]
  /-- the module standing for `H¹(N, M)` over `G ⧸ N` -/
  V : Type
  [addCommGroupV : AddCommGroup V]
  [topologicalSpaceV : TopologicalSpace V]
  [discreteTopologyV : DiscreteTopology V]
  [distribMulActionV : DistribMulAction (G ⧸ N) V]
  [continuousSMulV : ContinuousSMul (G ⧸ N) V]
  /-- the identification `H¹(N, M) ≃ V` -/
  e : continuousCohomology 1 (ofDiscreteModule ℤ N M) ≃+ V
  /-- the identification carries the conjugation action to the action on `V` -/
  e_conj (g : G) (x : continuousCohomology 1 (ofDiscreteModule ℤ N M)) :
    e (conj G M N g x) = (g : G ⧸ N) • e x

attribute [instance] EdgeCoefficients.addCommGroupM EdgeCoefficients.topologicalSpaceM
  EdgeCoefficients.discreteTopologyM EdgeCoefficients.distribMulActionM
  EdgeCoefficients.continuousSMulM EdgeCoefficients.addCommGroupV
  EdgeCoefficients.topologicalSpaceV EdgeCoefficients.discreteTopologyV
  EdgeCoefficients.distribMulActionV EdgeCoefficients.continuousSMulV

variable {G N}

/-- A morphism of edge coefficients: equivariant maps `f : M → M'` and `u : V → V'` such that `u`
corresponds to the map `H¹(N, M) → H¹(N, M')` induced by `f`. -/
structure EdgeCoefficients.Hom (C C' : EdgeCoefficients G N) where
  /-- the map of coefficient modules over `G` -/
  f : C.M →+ C'.M
  f_smul (g : G) (m : C.M) : f (g • m) = g • f m
  /-- the map of modules over `G ⧸ N` -/
  u : C.V →+ C'.V
  u_smul (q : G ⧸ N) (v : C.V) : u (q • v) = q • u v
  e_comm (x : continuousCohomology 1 (ofDiscreteModule ℤ N C.M)) :
    u (C.e x) = C'.e (ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (G := N) f.toIntLinearMap fun n m ↦ f_smul n m) 1 x)

/-- **Standard result (Hochschild–Serre; goal).** For a closed normal subgroup `N` of a profinite
group `G` there is a map `ρ : H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M))` on the kernel `H²(G, M)₁` of
restriction to `N`, natural in the coefficients, such that

```text
H²(G ⧸ N, M ^ N) → H²(G, M)₁ → H¹(G ⧸ N, H¹(N, M)) → H³(G ⧸ N, M ^ N)
```

is exact at `H²(G, M)₁`, and `ρ` is onto when `H³(G ⧸ N, M ^ N) = 0`. It continues the five-term
sequence proved above. Here `H¹(N, M)` is replaced by `V` through `C.e`, and `ρ C` is a function on
all of `H²(G, M)` that matters only on `H²(G, M)₁`, where it is additive.

This is the edge map that step G3 of the plan of `metrotower` uses (`splitglobal.tex`
l.156–172: "We can thus take their canonical Hochschild–Serre edge classes … On the kernel of
geometric degree the edge map is onto the middle term"), with `G = Π`, `N` the geometric group
and `G ⧸ N = G_{K,S}`; the norm compatibility of the classes `c_n` is the naturality.
G. Hochschild and J.-P. Serre, *Cohomology of group extensions*, Trans. Amer. Math. Soc. 74
(1953), 110–134; J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Thm. 2.4.1 (the spectral sequence for profinite groups); K. Dekimpe, M. Hartl
and S. Wauters, *A seven-term exact sequence for the cohomology of a group extension*,
J. Algebra 369 (2012), 70–95. -/
theorem exists_edge [CompactSpace G] [TotallyDisconnectedSpace G] (hN : IsClosed (N : Set G)) :
    ∃ ρ : (C : EdgeCoefficients G N) → continuousCohomology 2 (ofDiscreteModule ℤ G C.M) →
        continuousCohomology 1 (ofDiscreteModule ℤ (G ⧸ N) C.V),
      (∀ C : EdgeCoefficients G N, ∀ x ∈ restrictionKernel G C.M N,
        ∀ y ∈ restrictionKernel G C.M N, ρ C (x + y) = ρ C x + ρ C y) ∧
      (∀ C : EdgeCoefficients G N, ∀ x ∈ restrictionKernel G C.M N,
        ρ C x = 0 ↔ ∃ z, inflation G C.M N 2 z = x) ∧
      (∀ C : EdgeCoefficients G N, Subsingleton (continuousCohomology 3
          (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C.M))) →
        ∀ w, ∃ x ∈ restrictionKernel G C.M N, ρ C x = w) ∧
      (∀ (C C' : EdgeCoefficients G N) (φ : C.Hom C'), ∀ x ∈ restrictionKernel G C.M N,
        ρ C' (ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap φ.f.toIntLinearMap fun g m ↦ φ.f_smul g m) 2 x) =
          ContinuousCohomology.coeffMap
            (ofDiscreteModuleMap φ.u.toIntLinearMap fun q v ↦ φ.u_smul q v) 1 (ρ C x)) := by
  sorry

end Edge

end SectionConjecture.Foundations.HochschildSerre
