module

public import SectionConjecture.Definitions
public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The structure map of the étale quotient

Inertia at a point of `U` fixes every element of `AlgebraicClosure K` that is algebraic
over `k`. Hence `unramifiedKernel k boundary` lies in the kernel of `restriction k K`, and
restriction descends to `structureMap k boundary : G K ⧸ unramifiedKernel k boundary →ₜ* G k`,
the structure map π₁(U) → G_k. The condition on `s` in `EtaleSectionConjecture` says exactly
that `s` is a section of this map (`isSection_iff`).
-/
@[expose] public section

namespace SectionConjecture
open Field Polynomial
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The constants lie in every prolongation of a place of `K`. -/
theorem algebraMap_mem_of_isPlace {W : PlaceAbove K} (hW : IsPlace k (below W)) (c : k) :
    algebraMap k (AlgebraicClosure K) c ∈ W := by
  rw [IsScalarTower.algebraMap_apply k K (AlgebraicClosure K)]
  exact hW.2 c

/-- An element of `AlgebraicClosure K` that is algebraic over `k` lies in every prolongation of
a place of `K`: valuation rings are integrally closed. -/
theorem mem_of_isAlgebraic {W : PlaceAbove K} (hW : IsPlace k (below W))
    {x : AlgebraicClosure K} (hx : IsAlgebraic k x) : x ∈ W := by
  obtain ⟨p, hpm, hp⟩ := hx.isIntegral
  let φ : k →+* W := (algebraMap k (AlgebraicClosure K)).codRestrict W.toSubring
    (algebraMap_mem_of_isPlace hW)
  have hint : IsIntegral W x := by
    refine ⟨p.map φ, hpm.map φ, ?_⟩
    rw [eval₂_map]
    exact hp
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W)
    (K := AlgebraicClosure K)).mp hint
  exact y.2

/-- Inertia at a point of `U` fixes every element that is algebraic over `k`: such elements and
their nonzero differences are units of the prolongation, so they cannot be moved within its
maximal ideal. -/
theorem interiorInertia_fix {boundary : Finset (ValuationSubring K)} {g : G K}
    (hg : g ∈ interiorInertia k boundary) {x : AlgebraicClosure K} (hx : IsAlgebraic k x) :
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g) x = x := by
  obtain ⟨W, hW, -, -, hI⟩ := hg
  let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g
  have hσx : IsAlgebraic k (σ x) := hx.algHom (σ.toAlgHom.restrictScalars k)
  have hd : IsAlgebraic k (σ x - x) := hσx.sub hx
  rcases hI x (mem_of_isAlgebraic hW hx) with ⟨-, h0 | hinv⟩
  · exact sub_eq_zero.mp h0
  · exact (hinv (mem_of_isAlgebraic hW hd.inv)).elim

/-- An element of `G K` that fixes everything algebraic over `k` restricts to the identity. The
restriction map is defined through a chosen embedding `AlgebraicClosure k → AlgebraicClosure K`,
whose image consists of elements algebraic over `k`. -/
theorem restriction_eq_one_of_fix {g : G K} (hfix : ∀ x : AlgebraicClosure K, IsAlgebraic k x →
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g) x = x) :
    restriction k K g = 1 := by
  refine AlgEquiv.ext fun x => ?_
  have key := fun (y : AlgebraicClosure K) (hy : IsAlgebraic k y) => hfix y hy
  -- Reproduce the instances chosen in `absoluteGaloisGroup.map`.
  let _ : Algebra k K := (algebraMap k K).toAlgebra
  let ι : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := ι.toAlgebra
  change ((AlgEquiv.restrictScalars k g).restrictNormal (AlgebraicClosure k)) x = x
  apply (algebraMap (AlgebraicClosure k) (AlgebraicClosure K)).injective
  rw [AlgEquiv.restrictNormal_commutes]
  exact key (ι x) ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι)

/-- Inertia at a point of `U` restricts trivially to the constants. -/
theorem restriction_eq_one_of_mem_interiorInertia {boundary : Finset (ValuationSubring K)}
    {g : G K} (hg : g ∈ interiorInertia k boundary) : restriction k K g = 1 :=
  restriction_eq_one_of_fix fun _ hx => interiorInertia_fix hg hx

/-- The unramified kernel lies in the kernel of restriction to the constants. -/
theorem unramifiedKernel_le_ker (boundary : Finset (ValuationSubring K)) :
    unramifiedKernel k boundary ≤ (restriction k K : G K →* G k).ker := by
  have : T2Space (G k) := krullTopology_t2
  refine Subgroup.topologicalClosure_minimal _ ?_ ?_
  · exact Subgroup.normalClosure_le_normal fun g hg =>
      (MonoidHom.mem_ker).mpr (restriction_eq_one_of_mem_interiorInertia hg)
  · exact isClosed_singleton.preimage (restriction k K).continuous

variable (k) in
/-- The structure map π₁(U) → G_k: restriction to the constants, on the étale quotient. -/
noncomputable def structureMap (boundary : Finset (ValuationSubring K)) :
    G K ⧸ unramifiedKernel k boundary →ₜ* G k where
  toMonoidHom := QuotientGroup.lift _ (restriction k K : G K →* G k)
    (unramifiedKernel_le_ker boundary)
  continuous_toFun :=
    (QuotientGroup.isQuotientMap_mk (unramifiedKernel k boundary)).continuous_iff.mpr
      (restriction k K).continuous

@[simp]
theorem structureMap_mk (boundary : Finset (ValuationSubring K)) (g : G K) :
    structureMap k boundary (QuotientGroup.mk' (unramifiedKernel k boundary) g) =
      restriction k K g :=
  rfl

/-- The condition on `s` in `EtaleSectionConjecture` says that `s` is a section of
`structureMap`. -/
theorem isSection_iff (boundary : Finset (ValuationSubring K))
    (s : G k →ₜ* (G K ⧸ unramifiedKernel k boundary)) :
    (∀ g : G K, ∀ h : G k, QuotientGroup.mk' (unramifiedKernel k boundary) g = s h →
      restriction k K g = h) ↔ ∀ h : G k, structureMap k boundary (s h) = h := by
  constructor
  · intro hs h
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (unramifiedKernel k boundary) (s h)
    rw [← hg, structureMap_mk]
    exact hs g h hg
  · intro hs g h hg
    rw [← structureMap_mk, hg, hs]

end SectionConjecture

-- Status of the results that pages/results/structure-map.md names. Lean compares each comment with what it finds.
/-- info: 'SectionConjecture.unramifiedKernel_le_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SectionConjecture.unramifiedKernel_le_ker

/-- info: 'SectionConjecture.structureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SectionConjecture.structureMap

/-- info: 'SectionConjecture.isSection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SectionConjecture.isSection_iff
