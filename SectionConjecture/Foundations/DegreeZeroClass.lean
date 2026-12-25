import SectionConjecture.Foundations.ConnectingRelation
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Classes of invariant vectors in continuous cohomology

For a topological representation `X` of `G`, an invariant vector `u` has a class
`degreeZeroClass X u hu` in `H⁰(G, X)`. This file adds to TauCeti's results on it:

* `cup_degreeZeroClass`: the cup product with the class of an invariant vector `u` is the map
  induced by pairing with `u`;
* `degreeZeroClass_injective`: the class determines the vector;
* `exists_eq_of_degreeZeroClass_eq_coeffMap`: if the class of `v` comes from `H⁰(G, Y)`, then `v`
  is the image of an invariant vector of `Y`.
-/

namespace SectionConjecture.Foundations

open CategoryTheory TauCeti ContinuousCohomology ContinuousCoinduction
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass)

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G}

private theorem resolutionCup_const (P : TopPairing X Y Z) (u : Y.V)
    (hu : ∀ g : G, Y.ρ g u = u) : ∀ (m : ℕ) (hk : m = 0 + m)
    (a : (TopRep.resolutionX X (m + 1)).V),
    P.resolutionCup m 0 m hk (a, (TopRep.d Y 0).hom u) =
      (resolutionMap (X := X) (Y := Z) (ContinuousMonoidHom.id G)
        (pairingHom (MonoidHom.id G) P.flip u hu) (m + 1)).hom a
  | 0, _, a => ContinuousMap.ext fun g ↦ by
      rw [P.resolutionCup_zero_apply, P.pointwise_zero_apply]
      rfl
  | m + 1, hk, a => ContinuousMap.ext fun g ↦ by
      rw [P.resolutionCup_succ_apply]
      exact resolutionCup_const P u hu m _ (a g)

/-- **The cup product with the class of an invariant vector** `u` is the map induced by
`x ↦ P x u`, that is by `pairingHom` for the opposite pairing. -/
theorem cup_degreeZeroClass (P : TopPairing X Y Z) (m : ℕ) (w : continuousCohomology m X)
    (u : Y.V) (hu : ∀ g : G, Y.ρ g u = u) :
    P.cup m 0 w (degreeZeroClass Y u hu) =
      coeffMap (X := X) (Y := Z) (pairingHom (MonoidHom.id G) P.flip u hu) m w := by
  obtain ⟨w, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective m w
  refine Eq.trans ?_ (coeffMap_π (X := X) (Y := Z) (pairingHom (MonoidHom.id G) P.flip u hu)
    m w).symm
  rw [← TauCeti.ContinuousCohomology.π_degreeZeroCocycle, TopPairing.cup_π]
  congr 1
  apply (TopRep.homogeneousCochains Z).iCycles_injective m
  refine (P.iCycles_cupCocycles m 0 w _).trans ?_
  rw [iCycles_cocyclesMap_id]
  apply Subtype.ext
  refine (P.coe_cupCochain m 0 _ _).trans ?_
  rw [TauCeti.ContinuousCohomology.coe_iCycles_degreeZeroCocycle, P.resolutionCupPairing_apply]
  exact resolutionCup_const P u hu m _ _

/-- An invariant vector is determined by its class. -/
theorem degreeZeroClass_injective {u v : X.V} {hu : ∀ g : G, X.ρ g u = u}
    {hv : ∀ g : G, X.ρ g v = v} (h : degreeZeroClass X u hu = degreeZeroClass X v hv) : u = v := by
  have hu' := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := X) u hu
  have hv' := TauCeti.ContinuousCohomology.coe_zeroIso_hom_degreeZeroClass (X := X) v hv
  rw [h] at hu'
  exact hu'.symm.trans hv'

/-- A class of degree zero in the image of `Y` is the image of an invariant vector. -/
theorem exists_eq_of_degreeZeroClass_eq_coeffMap (κ : Y ⟶ Z) {v : Z.V}
    {hv : ∀ g : G, Z.ρ g v = v} {y : continuousCohomology 0 Y}
    (h : coeffMap κ 0 y = degreeZeroClass Z v hv) :
    ∃ u : Y.V, (∀ g : G, Y.ρ g u = u) ∧ κ.hom u = v := by
  obtain ⟨u, hu, rfl⟩ := TauCeti.ContinuousCohomology.exists_degreeZeroClass_eq y
  refine ⟨u, hu, ?_⟩
  exact degreeZeroClass_injective
    ((TauCeti.ContinuousCohomology.map_degreeZeroClass (X := Y) (ContinuousMonoidHom.id G) κ u
      hu).symm.trans h)

end SectionConjecture.Foundations
