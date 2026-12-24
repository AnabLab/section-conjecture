import SectionConjecture.Standard.OrbitShapiro

/-!
# Shapiro's lemma for the dimension of a twisted permutation representation

Let `Y` be the space of functions on a finite `G`-set `I` with values in `X`, with the diagonal
action, and let the stabilizers be open. Evaluation on the stabilizers of a set of orbit
representatives is an isomorphism `Hⁿ(G, Y) ≅ ∏ₖ Hⁿ(G_{rₖ}, X)` (`bijective_pi_sh`), so the
dimension of `Hⁿ(G, Y)` is the sum of the dimensions on the stabilizers (`finrank_eq_sum`).
-/

noncomputable section

open CategoryTheory ContRepresentation TauCeti

namespace SectionConjecture.Standard.OrbitShapiro

variable {R : Type} [CommRing R] [TopologicalSpace R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Type} [MulAction G I] {X Y : TopRep.{0} R G} (d : Coordinates G I X Y)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The orbit projection only depends on the orbit. -/
theorem proj_eq_of_orbit_eq {i j : I} (h : MulAction.orbit G i = MulAction.orbit G j) :
    proj d i = proj d j := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  apply ContinuousLinearMap.ext
  intro y
  apply d.e.injective
  funext k
  change d.e ((proj d i).hom y) k = d.e ((proj d j).hom y) k
  rw [proj_apply, proj_apply, h]

/-- Evaluation at a point kills the cohomology supported on another orbit. -/
theorem sh_proj_eq_zero {i j : I} (h : i ∉ MulAction.orbit G j) (n : ℕ)
    (a : continuousCohomology n Y) : sh d i n (onH (proj d j) n a) = 0 := by
  let v := permRep.subtypeHom (MulAction.stabilizer G i)
  have he : (TopRep.resFunctor v.toMonoidHom).map (proj d j) ≫ eval d i =
      eval d i ≫ ((0 : R) • 𝟙 _) := by
    rw [zero_smul, Limits.comp_zero]
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    apply ContinuousLinearMap.ext
    intro y
    change d.e ((proj d j).hom y) i = 0
    simp [h]
  have h' := ConcreteCategory.congr_hom
    (TauCeti.ContinuousCohomology.map_comp_coeffMap v (eval d i) (eval d i) (proj d j) _ he n) a
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply,
    ContinuousCohomology.coeffMap_smul_apply, zero_smul] at h'
  exact h'.symm

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Finite I]

/-- **Shapiro's lemma over orbits.** For a set of representatives `r` of the orbits of `G` on
`I`, with open stabilizers, evaluation on the stabilizers of the representatives is an
isomorphism `Hⁿ(G, Y) ≅ ∏ₖ Hⁿ(G_{rₖ}, X)`. -/
theorem bijective_pi_sh {ι : Type*} [Fintype ι] (r : ι → I)
    (hopen : ∀ i : I, IsOpen (MulAction.stabilizer G i : Set G))
    (hcover : ∀ i : I, ∃ k, i ∈ MulAction.orbit G (r k))
    (hdisj : ∀ k k', r k ∈ MulAction.orbit G (r k') → k = k') (n : ℕ) :
    Function.Bijective (LinearMap.pi fun k ↦ (sh d (r k) n).hom.toLinearMap) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ eq_zero_of_onH_proj d n a fun i ↦ ?_
    obtain ⟨k, hk⟩ := hcover i
    rw [proj_eq_of_orbit_eq d (MulAction.orbit_eq_iff.mpr hk)]
    exact (sh_surjective_and_proj d (r k) (hopen (r k)) n).2 a (congrFun ha k)
  · intro b
    choose a ha using fun k ↦ (sh_surjective_and_proj d (r k) (hopen (r k)) n).1 (b k)
    refine ⟨∑ k, onH (proj d (r k)) n (a k), funext fun k ↦ ?_⟩
    change sh d (r k) n (∑ k', onH (proj d (r k')) n (a k')) = b k
    rw [map_sum, Finset.sum_eq_single k]
    · rw [sh_proj, ha]
    · exact fun k' _ hk' ↦ sh_proj_eq_zero d (fun h ↦ hk' (hdisj k k' h).symm) n _
    · simp

/-- **Shapiro's lemma for the dimension over orbits.** For a set of representatives `r` of the
orbits of `G` on `I`, with open stabilizers and finite-dimensional cohomology on them,
`dim Hⁿ(G, Y) = ∑ₖ dim Hⁿ(G_{rₖ}, X)`. -/
theorem finrank_eq_sum {R : Type} [Field R] [TopologicalSpace R] {X Y : TopRep.{0} R G}
    (d : Coordinates G I X Y) {ι : Type*} [Fintype ι] (r : ι → I)
    (hopen : ∀ i : I, IsOpen (MulAction.stabilizer G i : Set G))
    (hcover : ∀ i : I, ∃ k, i ∈ MulAction.orbit G (r k))
    (hdisj : ∀ k k', r k ∈ MulAction.orbit G (r k') → k = k') (n : ℕ)
    (hfin : ∀ k, FiniteDimensional R
      (continuousCohomology n (TopRep.res (MulAction.stabilizer G (r k)).subtype X))) :
    Module.finrank R (continuousCohomology n Y) =
      ∑ k, Module.finrank R
        (continuousCohomology n (TopRep.res (MulAction.stabilizer G (r k)).subtype X)) := by
  rw [(LinearEquiv.ofBijective _ (bijective_pi_sh d r hopen hcover hdisj n)).finrank_eq,
    Module.finrank_pi_fintype]

end SectionConjecture.Standard.OrbitShapiro
