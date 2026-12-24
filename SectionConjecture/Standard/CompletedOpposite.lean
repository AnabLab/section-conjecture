import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

/-! # Inversion in the completed group algebra -/

namespace SectionConjecture.Standard

open TauCeti MulOpposite
open TauCeti.completedGroupAlgebra (proj)
open MonoidAlgebra (mapDomain)

private theorem monoidAlgebra_mapDomain_inv_mul
    {R G : Type*} [CommRing R] [Group G] (x y : MonoidAlgebra R G) :
    mapDomain Inv.inv (x * y) = mapDomain Inv.inv y * mapDomain Inv.inv x := by
  let e : MonoidAlgebra R G ≃+* (MonoidAlgebra R G)ᵐᵒᵖ :=
    (MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.inv' G)).trans
      ((MonoidAlgebra.mapRingEquiv Gᵐᵒᵖ (RingEquiv.toOpposite R)).trans
        MonoidAlgebra.opRingEquiv.symm)
  have he (z : MonoidAlgebra R G) : e z = op (mapDomain Inv.inv z) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, MonoidAlgebra.mapDomain_add, op_add, hz, hw]
    | single g r =>
      simp [e]
  exact op_injective (by rw [← he, op_mul, ← he, ← he, map_mul])

private noncomputable def completedInverse (R P : Type*)
    [CommRing R] [Group P] [TopologicalSpace P] (x : completedGroupAlgebra R P) :
    completedGroupAlgebra R P :=
  completedGroupAlgebra.mk R P (fun U ↦ mapDomain Inv.inv (proj R P U x))
    (fun U V h ↦ by
      let f : P ⧸ U.toSubgroup →* P ⧸ V.toSubgroup := QuotientGroup.mapOfLE h
      change mapDomain f (mapDomain Inv.inv (proj R P U x)) =
        mapDomain Inv.inv (proj R P V x)
      rw [← completedGroupAlgebra.mapDomain_mapOfLE_proj h x]
      change mapDomain f (mapDomain Inv.inv (proj R P U x)) =
        mapDomain Inv.inv (mapDomain f (proj R P U x))
      rw [MonoidAlgebra.mapDomain_mapDomain, MonoidAlgebra.mapDomain_mapDomain]
      congr 1
      funext a
      exact map_inv f a)

private theorem proj_completedInverse {R P : Type*}
    [CommRing R] [Group P] [TopologicalSpace P] (U : OpenNormalSubgroup P)
    (x : completedGroupAlgebra R P) :
    proj R P U (completedInverse R P x) = mapDomain Inv.inv (proj R P U x) := by
  rw [completedInverse, completedGroupAlgebra.proj_mk]

private theorem completedInverse_involutive (R P : Type*)
    [CommRing R] [Group P] [TopologicalSpace P] :
    Function.Involutive (completedInverse R P) := fun x ↦
  completedGroupAlgebra.ext fun U ↦ by
    simp only [proj_completedInverse, MonoidAlgebra.mapDomain_mapDomain]
    have h : (Inv.inv ∘ Inv.inv : P ⧸ U.toSubgroup → P ⧸ U.toSubgroup) = id :=
      funext inv_inv
    rw [h, MonoidAlgebra.mapDomain_id]

/-- Inverting the group elements in every quotient defines a ring equivalence from the
completed group algebra to its opposite. -/
noncomputable def completedGroupAlgebra_oppositeEquiv (R P : Type*)
    [CommRing R] [Group P] [TopologicalSpace P] :
    completedGroupAlgebra R P ≃+* (completedGroupAlgebra R P)ᵐᵒᵖ where
  toFun x := op (completedInverse R P x)
  invFun x := completedInverse R P (unop x)
  left_inv := completedInverse_involutive R P
  right_inv x := congrArg op (completedInverse_involutive R P (unop x))
  map_mul' x y := by
    rw [← op_mul]
    apply congrArg op
    apply completedGroupAlgebra.ext
    intro U
    simp only [proj_completedInverse, map_mul, monoidAlgebra_mapDomain_inv_mul]
  map_add' x y := by
    rw [← op_add]
    apply congrArg op
    apply completedGroupAlgebra.ext
    intro U
    simp only [proj_completedInverse, map_add, MonoidAlgebra.mapDomain_add]

/-- At each quotient the opposite equivalence pushes coefficients forward along inversion. -/
theorem proj_completedGroupAlgebra_oppositeEquiv {R P : Type*}
    [CommRing R] [Group P] [TopologicalSpace P] (U : OpenNormalSubgroup P)
    (x : completedGroupAlgebra R P) :
    proj R P U (unop (completedGroupAlgebra_oppositeEquiv R P x)) =
      mapDomain Inv.inv (proj R P U x) :=
  proj_completedInverse U x

/-- Left Noetherianity of a completed group algebra implies right Noetherianity. -/
theorem isNoetherianRing_completedGroupAlgebra_opposite (R P : Type*)
    [CommRing R] [Group P] [TopologicalSpace P]
    [IsNoetherianRing (completedGroupAlgebra R P)] :
    IsNoetherianRing (completedGroupAlgebra R P)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv _ (completedGroupAlgebra_oppositeEquiv R P)

end SectionConjecture.Standard
