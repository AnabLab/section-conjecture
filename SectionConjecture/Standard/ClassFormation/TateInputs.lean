import SectionConjecture.Standard.ClassFormation.FiniteComparison
import SectionConjecture.Standard.ClassFormation.TateLift

/-!
# Continuous cohomology hypotheses for the finite Tate theorem

On a finite discrete group, the positive-degree comparison transports the first and second
continuous cohomology hypotheses to Tate cohomology.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits TauCeti.TateCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [IsTopologicalGroup G] [Fintype G]

attribute [local instance] Subgroup.fintypeOfFinite

private noncomputable def subgroupTateEquiv (Y : TopRep.{u} (ULift.{u} ℤ) G)
    (S : Subgroup G) [Fintype S] (n : ℕ) (hn : 0 < n) :
    continuousCohomology n (TopRep.res S.subtype Y) ≃ₗ[ULift.{u} ℤ]
      tateCohomology (Rep.res S.subtype (FiniteComparison.underlyingRep Y)) (n : ℤ) :=
  FiniteComparison.discreteTateEquiv (TopRep.res S.subtype Y) n hn

/-- The finite Tate cup isomorphisms from continuous cohomology on the subgroups
(Milne, *Arithmetic Duality Theorems*, I, Theorem 0.2).
The continuous second cohomology of each subgroup is given as a cyclic group of the expected
order. A generator for the full group induces all the cup isomorphisms. -/
theorem exists_tateCup_bijective_of_subgroup_cohomology (Y : TopRep.{u} (ULift.{u} ℤ) G)
    (h : ∀ S : Subgroup G, Subsingleton (continuousCohomology 1 (TopRep.res S.subtype Y)) ∧
      Nonempty (ZMod (Nat.card S) ≃+ continuousCohomology 2 (TopRep.res S.subtype Y))) :
    ∃ t : tateCohomology (FiniteComparison.underlyingRep Y) 2, ∀ m : ℤ,
      Function.Bijective fun
        x : tateCohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) m ↦
        cup (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} ℤ)) (FiniteComparison.underlyingRep Y)
          m 2 (m + 2) rfl x t := by
  let N := FiniteComparison.underlyingRep Y
  have h₁ (S : Subgroup G) [Fintype S] : IsZero (tateCohomology (Rep.res S.subtype N) 1) := by
    have := (h S).1
    have : Subsingleton (tateCohomology (Rep.res S.subtype N) 1) :=
      (subgroupTateEquiv Y S 1 (by decide)).symm.injective.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  let e (S : Subgroup G) [Fintype S] :
      ZMod (Nat.card S) ≃+ tateCohomology (Rep.res S.subtype N) 2 :=
    (Classical.choice (h S).2).trans (subgroupTateEquiv Y S 2 (by decide)).toAddEquiv
  let eG : ZMod (Nat.card G) ≃+ tateCohomology N 2 := by
    let j : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
    rw [← Nat.card_congr j.toEquiv]
    exact (e ⊤).trans (((resIso j 2).app N).toLinearEquiv.toAddEquiv)
  refine ⟨eG 1, fun m ↦ cup_bijective_of_forall_isPGroup_ulift N (eG 1) ?_ ?_ ?_ ?_
    m (m + 2) rfl⟩
  · intro x
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (eG.symm x)
    refine ⟨z, ?_⟩
    rw [← map_zsmul, zsmul_one, hz, eG.apply_symm_apply]
  · exact (Nat.card_congr eG.symm.toEquiv).trans (Nat.card_zmod _)
  · intro p _ S _ _
    exact h₁ S
  · intro p _ S _ _
    exact (Nat.card_congr (e S).symm.toEquiv).trans (Nat.card_zmod _)

end SectionConjecture.Standard
