/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality

/-!
# Herbrand quotients under coinduction and change of group

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/TateCohomology/HerbrandQuotient.lean`.
Includes the comparison lemmas used for the local and semi-local factors and the finiteness
criterion for the two low-degree groups.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- A representation with nonzero Herbrand quotient has finite Tate cohomology in degrees `0` and
`-1`. -/
theorem finite_tateCohomology_of_herbrandQuotient_ne_zero {M : Rep R G}
    (h : herbrandQuotient M ≠ 0) :
    Finite (tateCohomology M 0) ∧ Finite (tateCohomology M (-1)) := by
  rwa [Ne, herbrandQuotient_eq_zero_iff, not_or, not_infinite_iff_finite,
    not_infinite_iff_finite] at h

/-- Isomorphic representations have the same Herbrand quotient. -/
theorem herbrandQuotient_eq_of_iso {M N : Rep R G} (e : M ≅ N) :
    herbrandQuotient M = herbrandQuotient N := by
  rw [herbrandQuotient_def, herbrandQuotient_def,
    Nat.card_congr ((tateCohomologyFunctor 0).mapIso e).toLinearEquiv.toEquiv,
    Nat.card_congr ((tateCohomologyFunctor (-1)).mapIso e).toLinearEquiv.toEquiv]

/-- **Shapiro's lemma for Herbrand quotients.** For a subgroup `S` of a finite cyclic group `G` and
a representation `A` of `S`, the coinduced representation `Coind_S^G A` has the same Herbrand
quotient over `G` as `A` has over `S`. Both quotients are ratios `|H²| / |H¹|` of ordinary group
cohomology, `S` being cyclic as well, and Shapiro's lemma `groupCohomology.coindIso` identifies the
cohomology of `Coind_S^G A` with that of `A` in every degree.

This computes the Herbrand quotient of a module whose factors are permuted transitively by `G`
from that of the stabilizer of one factor. For a cyclic extension `L/K` of number fields and a
place `v` of `K`, the module `∏_{w ∣ v} L_wˣ` is coinduced in this way from the decomposition group
of one place `w` acting on `L_wˣ`. -/
theorem herbrandQuotient_coind [IsCyclic G] (S : Subgroup G) [Fintype S] (A : Rep R S) :
    herbrandQuotient (Rep.coind S.subtype A) = herbrandQuotient A := by
  rw [herbrandQuotient_eq_natCard_H2_div_natCard_H1, herbrandQuotient_eq_natCard_H2_div_natCard_H1,
    Nat.card_congr (groupCohomology.coindIso A 2).toLinearEquiv.toEquiv,
    Nat.card_congr (groupCohomology.coindIso A 1).toLinearEquiv.toEquiv]

/-- **The Herbrand quotient is invariant under a compatible pair**: an isomorphism `e : G ≃* H`
of finite groups and an equivalence `e'` of coefficient modules intertwining the action of `G` on
`M` with the action of `H` on `N` through `e` give `M` and `N` the same Herbrand quotient. -/
theorem herbrandQuotient_eq_of_isIntertwiningMap {H : Type u} [Group H] [Fintype H]
    {M : Rep R G} {N : Rep R H} {e : G ≃* H} {e' : M.V ≃ₗ[R] N.V}
    (he : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) (e' : M.V →ₗ[R] N.V)) :
    herbrandQuotient M = herbrandQuotient N := by
  rw [herbrandQuotient_def, herbrandQuotient_def, natCard_tateCohomology_eq he 0,
    natCard_tateCohomology_eq he (-1)]

/-- Restriction along an isomorphism of finite groups does not change the Herbrand
quotient. -/
theorem herbrandQuotient_res_of_bijective {H : Type u} [Group H] [Fintype H]
    {f : H →* G} (hf : Function.Bijective f) (M : Rep R G) :
    herbrandQuotient (Rep.res f M) = herbrandQuotient M :=
  herbrandQuotient_eq_of_isIntertwiningMap
    (Rep.isIntertwiningMap_res M (MulEquiv.ofBijective f hf : H →* G))

end TauCeti.TateCohomology
