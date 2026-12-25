import SectionConjecture.Standard.HochschildSerreFinite
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.SingleDegree
import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Torsion
import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic

/-!
# The cohomological dimension of an extension

Let `N` be a closed normal subgroup of a profinite group `G`. Then
`cd_p G ≤ cd_p N + cd_p (G ⧸ N)` (J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number
Fields*, 2nd ed., Springer, 2008, Prop. 3.3.8): `CohomologicalDimensionLE.of_normal`. The draft
uses it in §5 (splitglobal.tex l.289–295) for the extensions `1 → Δ → Π → G_{K,S} → 1` and
`1 → Δ → Π_v → G_k → 1`.

Searched Mathlib and TauCeti: TauCeti has `cd_p U ≤ cd_p G` for closed subgroups and the five-term
sequence, but neither the spectral sequence nor this inequality.

The textbook proof reads it off the Hochschild–Serre spectral sequence. Here it is proved by
dimension shifting, with the acyclicity of `Coind_1^G X` for `N` and of `(Coind_1^G X) ^ N` for
`G ⧸ N` (`Standard.HochschildSerreFinite`):

* **`H^{≥1}(N, X) = 0`** (`subsingleton_of_subsingleton_quotient`). Then
  `0 → X ^ N → I ^ N → X' ^ N → 0` is exact for `I = Coind_1^G X` and `X' = I ⧸ X`, so
  `Hⁿ(G ⧸ N, X' ^ N) ≅ Hⁿ⁺¹(G ⧸ N, X ^ N)` for `n ≥ 1`, while `Hⁿ(G, X') ≅ Hⁿ⁺¹(G, X)`. By
  induction on `n`, starting from inflation–restriction, `Hⁿ(G ⧸ N, X ^ N) = 0` implies
  `Hⁿ(G, X) = 0`.
* **`H^{>β}(N, X) = 0`.** By induction on `β`: `Hᵇ(N, X') ≅ Hᵇ⁺¹(N, X)` for `b ≥ 1`, so `X'` has
  the bound `β - 1`, and `Hⁿ⁺¹(G, X) ≅ Hⁿ(G, X')`.
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre
  Standard.HochschildSerreFinite

variable {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal]
  (hN : IsClosed (N : Set G))

omit [N.Normal] in
include hN in
/-- **`Hᵇ(N, Coind_1^G X ⧸ X) ≅ Hᵇ⁺¹(N, X)`** for `b ≥ 1`: vanishing of `Hᵇ⁺¹(N, X)` gives
vanishing of `Hᵇ(N, Coind_1^G X ⧸ X)`. -/
theorem subsingleton_restrict_coindQuotient {X : Type} [AddCommGroup X] [TopologicalSpace X]
    [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X] (b : ℕ)
    [Subsingleton (continuousCohomology (b + 2) (ofDiscreteModule ℤ N X))] :
    Subsingleton (continuousCohomology (b + 1) (ofDiscreteModule ℤ N (CoindQuotient G ⊥ X))) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let R := (coindShortExact G ⊥ X).restrict N
  have := subsingleton_continuousCohomology_restrict_discreteCoind N (X := X) hN b
  have := subsingleton_continuousCohomology_restrict_discreteCoind N (X := X) hN (b + 1)
  have := R.isIso_delta (b + 1)
  exact (asIso (R.delta (b + 1))).toContinuousLinearEquiv.toEquiv.subsingleton

include hN in
/-- **Vanishing over `G ⧸ N` lifts to `G` when `N` is acyclic.** If `Hᵇ(N, X) = 0` for all
`b ≥ 1` and `Hⁿ(G ⧸ N, X ^ N) = 0`, `n ≥ 1`, then `Hⁿ(G, X) = 0`. -/
theorem subsingleton_of_subsingleton_quotient (n : ℕ) :
    ∀ (X : Type) [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
      [DistribMulAction G X] [ContinuousSMul G X],
      (∀ b, Subsingleton (continuousCohomology (b + 1) (ofDiscreteModule ℤ N X))) →
      Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N X))) →
      Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G X)) := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  induction n with
  | zero =>
    -- inflation–restriction
    intro X _ _ _ _ _ hX hXQ
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have := hX 0
    obtain ⟨y, rfl⟩ := (restriction_one_eq_zero_iff G X N x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]
  | succ n ih =>
    intro X _ _ _ _ _ hX hXQ
    let S := coindShortExact G ⊥ X
    let R := S.restrict N
    -- `X' = Coind_1^G X ⧸ X` is again acyclic for `N`
    have hX'N (b : ℕ) :
        Subsingleton (continuousCohomology (b + 1) (ofDiscreteModule ℤ N (CoindQuotient G ⊥ X))) :=
      have := hX (b + 1)
      subsingleton_restrict_coindQuotient N hN b
    -- `0 → X ^ N → I ^ N → X' ^ N → 0` is exact, as `H¹(N, X) = 0`
    let pN := explicitCoeff0 N (DiscreteCoind G ⊥ X) R.projDistribMulActionHom
    let iN := explicitCoeff0 N X R.inclDistribMulActionHom
    have hpN : Function.Surjective pN := by
      intro y
      have := hX 0
      have : Subsingleton (H1 N X) :=
        (explicitH1AddEquivContinuousCohomology N X).toEquiv.subsingleton
      have hy : y ∈ R.explicitDelta0.ker := Subsingleton.elim _ _
      rw [← R.explicitLongExact_H0C] at hy
      exact hy
    let S₁ : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N X)
        (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ X))
        (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)) :=
      { incl := iN
        proj := pN
        incl_equivariant := fun q x ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (S.incl_equivariant g x)
        proj_equivariant := fun q f ↦ by
          induction q using QuotientGroup.induction_on with | H g => ?_
          exact Subtype.ext (S.proj_equivariant g f)
        incl_injective := R.explicitLongExact_H0A
        proj_surjective := hpN
        exact := fun f ↦ by
          rw [← AddMonoidHom.mem_ker, ← R.explicitLongExact_H0B]
          rfl }
    -- `Hⁿ⁺¹(G ⧸ N, X' ^ N) ≅ Hⁿ⁺²(G ⧸ N, X ^ N)`
    have hX'Q : Subsingleton (continuousCohomology (n + 1)
        (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (CoindQuotient G ⊥ X)))) := by
      have := subsingleton_continuousCohomology_fixedPoints_discreteCoind N (X := X) n
      have := subsingleton_continuousCohomology_fixedPoints_discreteCoind N (X := X) (n + 1)
      have := S₁.isIso_delta (n + 1)
      exact (asIso (S₁.delta (n + 1))).toContinuousLinearEquiv.toEquiv.subsingleton
    -- the dimension shift `Hⁿ⁺²(G, X) ≅ Hⁿ⁺¹(G, X')`
    have := ih (CoindQuotient G ⊥ X) hX'N hX'Q
    exact (dimensionShiftIso G X (n + 1) n.succ_pos).toContinuousLinearEquiv.toEquiv.subsingleton

include hN in
/-- **`cd_p G ≤ cd_p N + cd_p (G ⧸ N)`** for a closed normal subgroup `N` of a profinite group
`G` (NSW Prop. 3.3.8), as the vanishing predicate: `cd_p N ≤ β` and `cd_p (G ⧸ N) ≤ α` give
`cd_p G ≤ α + β`. -/
theorem CohomologicalDimensionLE.of_normal {α β : ℕ}
    (hNcd : CohomologicalDimensionLE.{0} p N β)
    (hQcd : CohomologicalDimensionLE.{0} p (G ⧸ N) α) :
    CohomologicalDimensionLE.{0} p G (α + β) := by
  rw [cohomologicalDimensionLE_iff_forall_subsingleton_succ]
  suffices H : ∀ (b : ℕ) (X : Type) [AddCommGroup X] [TopologicalSpace X] [DiscreteTopology X]
      [DistribMulAction G X] [ContinuousSMul G X], IsPPrimaryTorsion p X →
      (∀ i, b < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N X))) →
      Subsingleton (continuousCohomology (α + b + 1) (ofDiscreteModule ℤ G X)) by
    intro X _ _ _ _ _ hX
    exact H β X hX fun i hi ↦ hNcd X hX i hi
  intro b
  induction b with
  | zero =>
    intro X _ _ _ _ _ hX hXN
    refine subsingleton_of_subsingleton_quotient N hN α X (fun b ↦ hXN (b + 1) b.succ_pos) ?_
    refine hQcd _ ?_ (α + 1) α.lt_succ_self
    exact hX.of_injective (FixedPoints.addSubgroup N X).subtype Subtype.val_injective
  | succ b ih =>
    intro X _ _ _ _ _ hX hXN
    have hX'N : ∀ i, b < i →
        Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N (CoindQuotient G ⊥ X))) := by
      intro i hi
      obtain ⟨c, rfl⟩ : ∃ c, i = c + 1 := ⟨i - 1, by omega⟩
      have := hXN (c + 2) (by omega)
      exact subsingleton_restrict_coindQuotient N hN c
    have := ih (CoindQuotient G ⊥ X) (isPPrimaryTorsion_coindQuotient G ⊥ X hX) hX'N
    exact (dimensionShiftIso G X (α + b + 1) (by omega)).toContinuousLinearEquiv.toEquiv.subsingleton

end SectionConjecture.Foundations
