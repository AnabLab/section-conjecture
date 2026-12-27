import SectionConjecture.Standard.SurfaceGroup
import TauCeti.Topology.Algebra.Group.Profinite.FiniteQuotients

/-!
# Finite quotients of surface groups and of their profinite completions

A topologically finitely generated profinite group is determined by its finite quotients
(`TauCeti.nonempty_continuousMulEquiv_of_forall_isFiniteContinuousQuotient_iff`). This file
prepares the use of this fact for the completion of the surface group `Γ_g`:

* `isFiniteContinuousQuotient_completion_iff`: the continuous finite quotients of the profinite
  completion of a group are the finite quotients of the group;
* `exists_surjective_surfaceGroup_iff`: `Γ_h` has the quotient `(ℤ/2)^n` if and only if
  `n ≤ 2h`, so the elementary abelian quotients determine `h`.
-/

namespace SectionConjecture.Standard.GeometricPi1

open CategoryTheory TauCeti ProfiniteGrp ProfiniteGrp.ProfiniteCompletion

/-- The continuous finite quotients of the profinite completion of `G` are the finite quotients
of `G`. -/
theorem isFiniteContinuousQuotient_completion_iff (G : Type) [Group G] (Q : Type) [Group Q]
    [Finite Q] : IsFiniteContinuousQuotient (completion (GrpCat.of G)) Q ↔
      ∃ f : G →* Q, Function.Surjective f := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  rw [isFiniteContinuousQuotient_iff_exists_continuous]
  constructor
  · rintro ⟨f, hf, hc⟩
    refine ⟨f.comp (eta (GrpCat.of G)).hom, ?_⟩
    have hd : DenseRange (f ∘ etaFn (GrpCat.of G)) :=
      hf.denseRange.comp (denseRange (GrpCat.of G)) hc
    exact Set.range_eq_univ.mp ((isClosed_discrete _).closure_eq.symm.trans hd.closure_eq)
  · rintro ⟨f, hf⟩
    let P : ProfiniteGrp := ProfiniteGrp.of Q
    let φ : GrpCat.of G ⟶ GrpCat.of P := GrpCat.ofHom f
    refine ⟨(lift φ).hom.toMonoidHom, fun q ↦ ?_, (lift φ).hom.continuous_toFun⟩
    obtain ⟨x, rfl⟩ := hf q
    exact ⟨eta (GrpCat.of G) x, congrArg (fun a : GrpCat.of G ⟶ GrpCat.of P ↦ a x)
      (lift_eta φ)⟩

/-- The profinite completion of a surface group is topologically finitely generated. -/
theorem isTopologicallyFinitelyGenerated_completion_surfaceGroup (g : ℕ) :
    IsTopologicallyFinitelyGenerated (completion (GrpCat.of (SurfaceGroup g))) := by
  classical
  let φ : SurfaceGroup g →* completion (GrpCat.of (SurfaceGroup g)) :=
    (eta (GrpCat.of (SurfaceGroup g))).hom
  refine isTopologicallyFinitelyGenerated_iff.mpr
    ⟨Finset.univ.image fun i ↦ φ (PresentedGroup.of i), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_comp', ← MonoidHom.map_closure,
    PresentedGroup.closure_range_of, ← MonoidHom.range_eq_map]
  exact SetLike.coe_injective (denseRange (GrpCat.of (SurfaceGroup g))).closure_eq

/-- The elementary abelian `2`-group of rank `n`, written multiplicatively. -/
abbrev ElemTwo (n : ℕ) : Type := Multiplicative (Fin n → ZMod 2)

/-- `(ℤ/2)^n` is a quotient of `Γ_h` if and only if `n ≤ 2h`. -/
theorem exists_surjective_surfaceGroup_iff (h n : ℕ) :
    (∃ f : SurfaceGroup h →* ElemTwo n, Function.Surjective f) ↔ n ≤ 2 * h := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    -- a homomorphism is determined by the images of the generators; count characters
    let v : Fin h ⊕ Fin h → (Fin n → ZMod 2) := fun i ↦ (f (PresentedGroup.of i)).toAdd
    have hspan : Submodule.span (ZMod 2) (Set.range v) = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      obtain ⟨y, hy⟩ := hf (Multiplicative.ofAdd x)
      have hy' : y ∈ Subgroup.closure (Set.range (PresentedGroup.of
          (rels := {surfaceRelator h}))) := by
        rw [PresentedGroup.closure_range_of]; trivial
      have key : ∀ z ∈ Subgroup.closure (Set.range (PresentedGroup.of
          (rels := {surfaceRelator h}))),
          (f z).toAdd ∈ Submodule.span (ZMod 2) (Set.range v) := by
        intro z hz
        induction hz using Subgroup.closure_induction with
        | mem z hz =>
          obtain ⟨i, rfl⟩ := hz
          exact Submodule.subset_span ⟨i, rfl⟩
        | one => rw [map_one]; exact zero_mem _
        | mul a b _ _ ha hb => rw [map_mul]; exact add_mem ha hb
        | inv a _ ha => rw [map_inv]; exact neg_mem ha
      have := key y hy'
      rwa [hy] at this
    have := finrank_range_le_card (R := ZMod 2) v
    rw [Set.finrank, hspan, finrank_top] at this
    simpa [two_mul] using this
  · intro hn
    have e : Fin h ⊕ Fin h ≃ Fin (2 * h) := finSumFinEquiv.trans (finCongr (two_mul h).symm)
    let v : Fin h ⊕ Fin h → ElemTwo n := fun i ↦
      if hi : (e i : ℕ) < n then Multiplicative.ofAdd (Pi.single ⟨e i, hi⟩ 1) else 1
    have hrel : ∀ r ∈ ({surfaceRelator h} : Set (FreeGroup (Fin h ⊕ Fin h))),
        FreeGroup.lift v r = 1 := by
      rintro _ rfl
      rw [surfaceRelator, map_list_prod]
      refine List.prod_eq_one fun x hx ↦ ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    refine ⟨PresentedGroup.toGroup hrel, ?_⟩
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro x -
    have hx : x = ∏ i : Fin n, Multiplicative.ofAdd (Pi.single i (x.toAdd i)) := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_prod]
      exact (Finset.univ_sum_single x.toAdd).symm
    rw [hx]
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    have hgen : Multiplicative.ofAdd (Pi.single i 1 : Fin n → ZMod 2) ∈
        (PresentedGroup.toGroup hrel).range := by
      refine ⟨PresentedGroup.of (e.symm ⟨i, by omega⟩), ?_⟩
      rw [PresentedGroup.toGroup.of]
      simp [v]
    rcases (show x.toAdd i = 0 ∨ x.toAdd i = 1 from by
      generalize x.toAdd i = z; revert z; decide) with h0 | h1
    · rw [h0, Pi.single_zero]; exact one_mem _
    · rw [h1]; exact hgen

end SectionConjecture.Standard.GeometricPi1
