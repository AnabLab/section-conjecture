/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Regular.SMul

/-!
# Orbits and norms of permutation modules

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, files
`TauCeti/Algebra/GroupAction/OrbitRelQuotient.lean`,
`TauCeti/RepresentationTheory/OfMulAction.lean`,
`TauCeti/RepresentationTheory/Coinvariants.lean`.
Includes the sigma orbit equivalence, the coefficients of norms and the comparison of
the norm kernel with the coinvariant kernel.
Qualifies `_root_.MulAction` inside the `TauCeti` namespace.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

section Sigma

variable {ι : Type*} {Y : ι → Type*} [∀ i, MulAction G (Y i)]

/-- The stabilizer of a point in a sigma type is its stabilizer in its fibre. -/
@[simp]
theorem MulAction.stabilizer_sigma_mk (i : ι) (y : Y i) :
    MulAction.stabilizer G (Sigma.mk i y) = MulAction.stabilizer G y := by
  ext g
  simp

/-- The orbit space of a componentwise sigma action is the sigma type of the fibre orbit
spaces. No transitivity or nonemptiness hypotheses are needed. -/
def MulAction.orbitRelQuotientSigmaEquiv :
    MulAction.orbitRel.Quotient G (Σ i, Y i) ≃ Σ i, MulAction.orbitRel.Quotient G (Y i) where
  toFun := Quotient.lift (fun y ↦ Sigma.mk y.1 (Quotient.mk'' y.2)) <| by
    rintro ⟨i, y⟩ ⟨j, z⟩ ⟨g, hg⟩
    cases congrArg Sigma.fst hg
    exact congrArg (Sigma.mk i) (Quotient.sound ⟨g, by simpa using hg⟩)
  invFun q := Quotient.map' (s₁ := MulAction.orbitRel G (Y q.1))
    (s₂ := MulAction.orbitRel G (Σ i, Y i)) (Sigma.mk q.1)
    (fun _ _ ⟨g, hg⟩ ↦ ⟨g, by simp only [Sigma.smul_mk, hg]⟩) q.2
  left_inv := by rintro ⟨i, y⟩; rfl
  right_inv := by
    rintro ⟨i, q⟩
    induction q using Quotient.inductionOn'
    rfl

/-- The sigma orbit equivalence sends a point to its fibre index and its fibre orbit. -/
@[simp]
theorem MulAction.orbitRelQuotientSigmaEquiv_mk (y : Σ i, Y i) :
    MulAction.orbitRelQuotientSigmaEquiv
        (Quotient.mk'' y : MulAction.orbitRel.Quotient G (Σ i, Y i)) =
      Sigma.mk y.1 (Quotient.mk'' y.2) :=
  (rfl)

/-- The inverse sends a fibre orbit to the orbit of the corresponding sigma point. -/
@[simp]
theorem MulAction.orbitRelQuotientSigmaEquiv_symm_mk (i : ι) (y : Y i) :
    (MulAction.orbitRelQuotientSigmaEquiv (G := G) (Y := Y)).symm
        ⟨i, Quotient.mk'' y⟩ = Quotient.mk'' (Sigma.mk i y) :=
  (rfl)

end Sigma

end TauCeti

namespace TauCeti

open Representation MonoidAlgebra _root_.MulAction

variable {k X : Type*} [Semiring k]

/-! ### Norms and invariant vectors -/

section Norm

variable {G : Type*} [Group G] [MulAction G X]

/-- A vector of `k[X]` fixed by the permutation representation has the same coefficient at every
point of an orbit. -/
theorem coeff_smul_of_forall_ofMulAction_eq {v : k[X]} (hv : ∀ g, ofMulAction k G X g v = v)
    (g : G) (x : X) : v.coeff (g • x) = v.coeff x := by
  conv_rhs => rw [← hv g⁻¹]
  rw [coeff_ofMulAction, inv_inv]

/-- Two vectors of `k[X]` fixed by the permutation representation are equal as soon as they agree
at the chosen representative of every orbit. -/
theorem eq_of_coeff_out_eq_of_forall_ofMulAction_eq {v w : k[X]}
    (hv : ∀ g, ofMulAction k G X g v = v) (hw : ∀ g, ofMulAction k G X g w = w)
    (h : ∀ ω : MulAction.orbitRel.Quotient G X, v.coeff ω.out = w.coeff ω.out) : v = w := by
  ext x
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk (MulAction.orbitRel G X) x).out :=
    Quotient.mk_out (s := MulAction.orbitRel G X) x
  rw [← coeff_smul_of_forall_ofMulAction_eq hv g, ← coeff_smul_of_forall_ofMulAction_eq hw g, hg,
    h]

variable [Fintype G]

/-- The coefficient of the norm `∑ g, g • v` of `v : k[X]` at `x` is the sum of the coefficients of
`v` at the points `g • x`. -/
@[simp]
theorem coeff_norm_ofMulAction (v : k[X]) (x : X) :
    ((ofMulAction k G X).norm v).coeff x = ∑ g : G, v.coeff (g • x) := by
  simp only [Representation.norm, LinearMap.sum_apply, coeff_sum, Finsupp.finsetSum_apply,
    coeff_ofMulAction]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

/-- The norm of `single x r` has coefficient `|G_x| • r` at `x`, where `G_x` is the stabilizer
of `x`. -/
theorem coeff_norm_ofMulAction_single_self (x : X) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff x = Nat.card (stabilizer G x) • r := by
  classical
  simp only [coeff_norm_ofMulAction, coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 2
  ext g
  simp [eq_comm]

/-- The norm of `single x r` vanishes off the orbit of `x`. -/
theorem coeff_norm_ofMulAction_single_of_notMem_orbit {x y : X} (h : y ∉ orbit G x) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff y = 0 := by
  classical
  refine (coeff_norm_ofMulAction _ _).trans (Finset.sum_eq_zero fun g _ ↦ ?_)
  rw [coeff_single, Finsupp.single_apply, ite_eq_right_iff]
  rintro rfl
  exact absurd ⟨g⁻¹, inv_smul_smul g y⟩ h

end Norm

end TauCeti

open MonoidAlgebra MulAction

namespace Representation

section Semiring

variable {k G X : Type*} [Semiring k]

/-- The orbit sums of the norm `∑ g, g • v` of `v : k[X]` are `|G|` times those of `v`. -/
@[simp]
theorem _root_.MonoidAlgebra.mapDomainLinearMap_orbitRel_mk_norm_ofMulAction
    [Group G] [Fintype G] [MulAction G X] (v : k[X]) :
    mapDomainLinearMap k k (Quotient.mk (orbitRel G X)) ((ofMulAction k G X).norm v) =
      Fintype.card G • mapDomainLinearMap k k (Quotient.mk (orbitRel G X)) v := by
  simp [Representation.norm, LinearMap.sum_apply]

end Semiring

section Permutation

variable {k G X : Type*} [CommRing k]

/-- If multiplication by `|G|` is injective on the coefficient ring, an element of the permutation
representation `k[X]` of a finite group `G` with vanishing norm lies in the coinvariant kernel: its
orbit sums are killed by `|G|`, hence vanish. -/
theorem ker_norm_ofMulAction_le_coinvariantsKer [Group G] [Fintype G] [MulAction G X]
    (hk : IsSMulRegular k (Fintype.card G)) :
    LinearMap.ker (ofMulAction k G X).norm ≤ Coinvariants.ker (ofMulAction k G X) := by
  intro v hv
  rw [coinvariantsKer_ofMulAction_eq_ker, LinearMap.mem_ker]
  have h := v.mapDomainLinearMap_orbitRel_mk_norm_ofMulAction (G := G)
  rw [LinearMap.mem_ker.1 hv, map_zero] at h
  ext ω
  have hω := congr($(h).coeff ω)
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_smul_apply] at hω
  exact hk (hω.symm.trans (smul_zero _).symm)

end Permutation

end Representation
