/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Transport of unramifiedness at infinity

Ported from the TauCetiProject/TauCeti repository at
`946f51ba1a8d53a65af9af53956768254531a388`, file
`TauCeti/NumberTheory/NumberField/InfinitePlace/Transport.lean`.
Only the transport of infinite places, their multiplicities and unramifiedness is included.
-/

public section

namespace NumberField.InfinitePlace

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- The bijection between the infinite places of two fields induced by a ring isomorphism
`e : K ≃+* L`, sending `w` to `w.comap e.symm`. -/
def equivOfRingEquiv (e : K ≃+* L) : InfinitePlace K ≃ InfinitePlace L where
  toFun w := w.comap (e.symm : L →+* K)
  invFun w := w.comap (e : K →+* L)
  left_inv w := by
    dsimp only
    rw [← comap_comp]
    convert w.comap_id
    ext x
    exact e.symm_apply_apply x
  right_inv w := by
    dsimp only
    rw [← comap_comp]
    convert w.comap_id
    ext x
    exact e.apply_symm_apply x

-- Not `@[simp]`: unfolding `equivOfRingEquiv` to `comap` would take the `equivOfRingEquiv_*`
-- lemmas out of simp normal form.
/-- `equivOfRingEquiv e` sends an infinite place `w` to `w.comap e.symm`. -/
theorem equivOfRingEquiv_eq_comap (e : K ≃+* L) (w : InfinitePlace K) :
    equivOfRingEquiv e w = w.comap (e.symm : L →+* K) :=
  (rfl)

/-- Evaluating `equivOfRingEquiv e w` at `x : L` evaluates `w` at `e.symm x`. -/
@[simp]
theorem equivOfRingEquiv_apply (e : K ≃+* L) (w : InfinitePlace K) (x : L) :
    equivOfRingEquiv e w x = w (e.symm x) := by
  rw [equivOfRingEquiv_eq_comap, comap_apply, RingHom.coe_coe]

/-- Transport along a ring isomorphism preserves realness of infinite places. -/
@[simp]
theorem isReal_equivOfRingEquiv_iff (e : K ≃+* L) (w : InfinitePlace K) :
    (equivOfRingEquiv e w).IsReal ↔ w.IsReal := by
  rw [equivOfRingEquiv_eq_comap]
  exact isReal_comap_iff e.symm

/-- Transport along a ring isomorphism preserves the multiplicity of an infinite place. -/
@[simp]
theorem mult_equivOfRingEquiv (e : K ≃+* L) (w : InfinitePlace K) :
    (equivOfRingEquiv e w).mult = w.mult := by
  by_cases hw : w.IsReal <;> simp [mult, hw]

/-- An infinite place `w'` of `L` equals `equivOfRingEquiv e w` precisely when `e` intertwines `w`
and `w'` on every element of `K`. -/
theorem eq_equivOfRingEquiv_iff {e : K ≃+* L} {w : InfinitePlace K} {w' : InfinitePlace L} :
    w' = equivOfRingEquiv e w ↔ ∀ x, w' (e x) = w x := by
  refine ⟨fun h x ↦ by subst h; simp, fun h ↦ InfinitePlace.ext _ _ fun y ↦ ?_⟩
  rw [equivOfRingEquiv_apply, ← h, e.apply_symm_apply]

/-- **Unramifiedness of an infinite place transports across compatible field isomorphisms.** -/
theorem isUnramified_equivOfRingEquiv_iff {K' L' : Type*} [Field K'] [Field L']
    [Algebra K L] [Algebra K' L'] (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L))
    (w : InfinitePlace L) :
    (equivOfRingEquiv g w).IsUnramified K' ↔ w.IsUnramified K := by
  have hsub : (equivOfRingEquiv g w).comap (algebraMap K' L') =
      equivOfRingEquiv f (w.comap (algebraMap K L)) :=
    eq_equivOfRingEquiv_iff.mpr fun x ↦ by
      have hx : algebraMap K' L' (f x) = g (algebraMap K L x) := RingHom.congr_fun hcomp x
      simp [hx]
  rw [IsUnramified, IsUnramified, hsub, mult_equivOfRingEquiv, mult_equivOfRingEquiv]

/-- **Unramifiedness at all infinite places transports across compatible field isomorphisms.** -/
theorem _root_.IsUnramifiedAtInfinitePlaces.of_equiv_equiv {K' L' : Type*} [Field K'] [Field L']
    [Algebra K L] [Algebra K' L'] [IsUnramifiedAtInfinitePlaces K L]
    (f : K ≃+* K') (g : L ≃+* L')
    (hcomp : (algebraMap K' L').comp (f : K →+* K') = (g : L →+* L').comp (algebraMap K L)) :
    IsUnramifiedAtInfinitePlaces K' L' :=
  ⟨fun w' ↦ by
    obtain ⟨w, rfl⟩ := (equivOfRingEquiv g).surjective w'
    exact (isUnramified_equivOfRingEquiv_iff f g hcomp w).mpr (w.isUnramified K)⟩

end NumberField.InfinitePlace
