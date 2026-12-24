import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.GroupTheory.Index

/-!
# Permutation modules and Shapiro's lemma for continuous cohomology

For a topological group `G`, a subgroup `H` and a topological `R`-module `A`, the permutation
module `A[G/H]` is the module of functions `G ⧸ H → A` with `(g • φ)(x) = φ(g⁻¹ • x)`
(`permRep`). For `H` of finite index it is the module induced, and coinduced, from the trivial
module `A` of `H`. It comes with
* `permRep.sum : A[G/H] → A`, the pushforward to the point, `φ ↦ ∑ₓ φ x`;
* `permRep.const : A → A[G/H]`, the constant functions;
* `permRep.evalBase : A[G/H] → A`, evaluation at the coset `H`, which is `H`-equivariant.

Shapiro's lemma (`bijective_shapiroMap`) says that restriction to `H` followed by `evalBase`
is an isomorphism `Hⁿ(G, A[G/H]) ≅ Hⁿ(H, A)` for `H` open of finite index.

The draft uses these modules in §5 (`splitglobal.tex` l.132–154, eq:metrogeo, and l.314–322,
eq:index): the specialization of the completed group ring to the cover `C_n` is the permutation
module `ℤ_p[T_n]` of the subgroup of `Π` fixing the origin of `T_n`.

Searched Mathlib and TauCeti. Mathlib has the coinduced module `coind₁` of the standard
resolution only. TauCeti proves Shapiro's lemma for discrete coefficients
(`TauCeti/RepresentationTheory/Homological/ContCohomology/Shapiro/AllDegrees.lean`). Since #662
those files compile with our Mathlib.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory ContRepresentation

variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  (A : Type) [AddCommGroup A] [Module R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul R A]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action of `G` on functions on `G ⧸ H`: `(g • φ)(x) = φ(g⁻¹ • x)`. -/
def permAction (H : Subgroup G) : G →* ((G ⧸ H → A) →L[R] (G ⧸ H → A)) where
  toFun g := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_smul]

omit [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul R A] [TopologicalSpace G]
  [IsTopologicalGroup G] in
@[simp]
theorem permAction_apply (H : Subgroup G) (g : G) (φ : G ⧸ H → A) (x : G ⧸ H) :
    permAction R A H g φ x = φ (g⁻¹ • x) :=
  rfl

/-- **The permutation module** `A[G/H]`: functions `G ⧸ H → A`, with `G` acting by
`(g • φ)(x) = φ(g⁻¹ • x)`. -/
abbrev permRep (H : Subgroup G) : TopRep R G :=
  TopRep.of (ContRepresentation.ofMonoidHom (permAction R A H))

/-- The trivial representation of `G` on `A`. -/
abbrev trivialRep (G : Type) [Group G] : TopRep R G :=
  TopRep.of (ContRepresentation.trivial R G A)

namespace permRep

variable {R A}

/-- **The pushforward to the point** `A[G/H] → A`, `φ ↦ ∑ₓ φ x`, for `H` of finite index. -/
def sum (H : Subgroup G) [H.FiniteIndex] : permRep R A H ⟶ trivialRep R A G :=
  letI := Fintype.ofFinite (G ⧸ H)
  TopRep.ofHom
    { toContinuousLinearMap := ∑ x : G ⧸ H, ContinuousLinearMap.proj x
      isIntertwining' := fun g ↦ by
        ext φ
        simp only [ContinuousLinearMap.comp_apply, sum_apply,
          ContinuousLinearMap.proj_apply, ContRepresentation.trivial_apply]
        change ∑ x : G ⧸ H, φ (g⁻¹ • x) = ∑ x : G ⧸ H, φ x
        exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl }

/-- **The constant functions** `A → A[G/H]`. -/
def const (H : Subgroup G) : trivialRep R A G ⟶ permRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id R A
      isIntertwining' := fun g ↦ by
        ext a x
        rfl }

/-- `H` as a topological group, with its inclusion. -/
abbrev subtypeHom (H : Subgroup G) : H →ₜ* G :=
  ⟨H.subtype, continuous_subtype_val⟩

/-- **Evaluation at the coset `H`**, `A[G/H] → A`, which is `H`-equivariant. Composed with
restriction to `H` it gives Shapiro's map. -/
def evalBase (H : Subgroup G) :
    TopRep.res (subtypeHom H : H →* G) (permRep R A H) ⟶ trivialRep R A H :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.proj ((1 : G) : G ⧸ H)
      isIntertwining' := fun h ↦ by
        ext φ
        change φ ((h : G)⁻¹ • ((1 : G) : G ⧸ H)) = φ ((1 : G) : G ⧸ H)
        congr 1
        rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]
        exact h.2 }

end permRep

/-- **Shapiro's map** `Hⁿ(G, A[G/H]) → Hⁿ(H, A)`: restriction to `H` followed by evaluation at
the coset `H`. -/
abbrev shapiroMap (H : Subgroup G) (n : ℕ) :
    continuousCohomology n (permRep R A H) ⟶ continuousCohomology n (trivialRep R A H) :=
  ContinuousCohomology.map (permRep.subtypeHom H) (permRep.evalBase H) n

/-- **Standard result.** Shapiro's lemma: for an open subgroup `H` of finite index in a
profinite group `G` and a topological module `A`, restriction to `H` followed by evaluation at
the coset `H` is an isomorphism `Hⁿ(G, A[G/H]) ≅ Hⁿ(H, A)` of continuous cohomology. Since
`G ⧸ H` is finite and discrete, `A[G/H]` is the coinduced module of continuous maps
`f : G → A` with `f (h g) = f g`, and the proof for discrete modules applies to continuous
cochains. J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, Proposition 1.6.4; for continuous cochains and topological modules, J. Tate,
*Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2.

TauCeti proves this for discrete coefficients (`ContCohomology/Shapiro/AllDegrees.lean`,
`isIso_shapiroMap`). Since #662 those files compile with our Mathlib, so a proof can start from
there. -/
theorem bijective_shapiroMap [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) [H.FiniteIndex]
    (n : ℕ) : Function.Bijective (shapiroMap R A H n) := by
  sorry

end SectionConjecture.Standard

end
