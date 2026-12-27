import SectionConjecture.Standard.CoverSpecialization.ValueGroup
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Directed unions of discrete valuation rings

We collect what we need about a valuation ring `W` which is a directed union of discrete valuation
rings `R i`, with local inclusions: `W` has rank one, and smooth algebras over `W` which are defined
over all `R i` have the value group of `W` at the generic points of the special fibre.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open TensorProduct

/-- `W` is the directed union of the discrete valuation rings `R i`, with local inclusions. -/
structure IsDiscreteUnion {W I : Type*} [CommRing W] [IsDomain W] [Preorder I]
    (R : I → Subring W) : Prop where
  mono : Monotone R
  exists_mem (w : W) : ∃ i, w ∈ R i
  isDiscreteValuationRing (i : I) : IsDiscreteValuationRing (R i)
  isUnit (i : I) (x : R i) (hx : IsUnit (x : W)) : IsUnit x

namespace IsDiscreteUnion

variable {W I : Type*} [CommRing W] [IsDomain W] [Preorder I] [IsDirectedOrder I]
  {R : I → Subring W} (hR : IsDiscreteUnion R)
include hR

/-- `W` has rank one. -/
theorem exists_dvd_pow {x y : W} (hx : x ≠ 0) (hy : ¬ IsUnit y) : ∃ n, x ∣ y ^ n := by
  obtain ⟨i, hi⟩ := hR.exists_mem x
  obtain ⟨j, hj⟩ := hR.exists_mem y
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have := hR.isDiscreteValuationRing k
  let x' : R k := ⟨x, hR.mono hik hi⟩
  let y' : R k := ⟨y, hR.mono hjk hj⟩
  suffices ∃ n, x' ∣ y' ^ n by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, map_dvd (R k).subtype hn⟩
  have hx' : x' ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  by_cases hy0 : y' = 0
  · exact ⟨1, by rw [hy0, pow_one]; exact dvd_zero _⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R k)
  obtain ⟨m, hm⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx' hπ
  have hyu : ¬ IsUnit y' := fun h ↦ hy (h.map (R k).subtype)
  have hπy : π ∣ y' := by
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq]
    exact hyu
  exact ⟨m, hm.dvd.trans (pow_dvd_pow_of_dvd hπy m)⟩

omit [IsDirectedOrder I] in
theorem flat (i : I) : Module.Flat (R i) W := by
  have := hR.isDiscreteValuationRing i
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

omit [IsDirectedOrder I] in
theorem isLocalHom (i : I) : IsLocalHom (algebraMap (R i) W) := ⟨fun x hx ↦ hR.isUnit i x hx⟩

omit [IsDirectedOrder I] in
/-- There is a nonzero nonunit. -/
theorem exists_ne_zero [Nonempty I] : ∃ ϖ : W, ϖ ≠ 0 ∧ ¬ IsUnit ϖ := by
  let i := Classical.arbitrary I
  have := hR.isDiscreteValuationRing i
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R i)
  exact ⟨π, fun h ↦ hπ.ne_zero (Subtype.ext h), fun h ↦ hπ.not_isUnit (hR.isUnit i π h)⟩

/-- The fraction field is obtained by inverting one element. -/
theorem isLocalizationAway (K : Type*) [Field K] [Algebra W K] [IsFractionRing W K] {ϖ : W}
    (h0 : ϖ ≠ 0) (hϖ : ¬ IsUnit ϖ) : IsLocalization.Away ϖ K := by
  refine (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers ϖ) (nonZeroDivisors W) ?_
    fun w hw ↦ ?_).mpr inferInstance
  · exact Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h0)
  · obtain ⟨n, hn⟩ := hR.exists_dvd_pow (nonZeroDivisors.ne_zero hw) hϖ
    exact ⟨_, ⟨n, rfl⟩, hn⟩

/-- Smooth `W`-algebras which are defined over all `R i` have the value group of `W` at the generic
points of the special fibre. -/
theorem exists_mul_eq [IsLocalRing W] {D C₀ C : Type*} [CommRing D] [CommRing C₀] [CommRing C]
    [Algebra D W] [Algebra D C₀] [Algebra.Smooth D C₀] [Algebra C₀ C] [Algebra W C] [Algebra D C]
    [IsScalarTower D C₀ C] [IsScalarTower D W C] [Algebra.IsPushout D W C₀ C]
    (hD : ∀ i d, algebraMap D W d ∈ R i) (ξ : Ideal C)
    (hξ : ξ ∈ ((IsLocalRing.maximalIdeal W).map (algebraMap W C)).minimalPrimes) (c : C)
    (hc : ∀ s ∉ ξ, s * c ≠ 0) :
    ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * c = t * algebraMap W C w := by
  let _ (i : I) : Algebra D (R i) := ((algebraMap D W).codRestrict (R i) (hD i)).toAlgebra
  have (i : I) : IsScalarTower D (R i) W := .of_algebraMap_eq fun _ ↦ rfl
  let ρ (i : I) : R i ⊗[D] C₀ →ₐ[D] C := Algebra.TensorProduct.lift
    ((IsScalarTower.toAlgHom D W C).comp (IsScalarTower.toAlgHom D (R i) W))
    (IsScalarTower.toAlgHom D C₀ C) fun _ _ ↦ Commute.all _ _
  have hρ (i : I) (x : R i) (y : C₀) : ρ i (x ⊗ₜ y) = algebraMap W C x * algebraMap C₀ C y :=
    Algebra.TensorProduct.lift_tmul ..
  have hmono {i j : I} (hij : i ≤ j) (a : R i ⊗[D] C₀) : ∃ b, ρ j b = ρ i a := by
    induction a with
    | tmul x y => exact ⟨(⟨x, hR.mono hij x.2⟩ : R j) ⊗ₜ y, by rw [hρ, hρ]⟩
    | add a a' h h' =>
      obtain ⟨b, hb⟩ := h
      obtain ⟨b', hb'⟩ := h'
      exact ⟨b + b', by rw [map_add, map_add, hb, hb']⟩
  have hsurj : ∃ i a, ρ i a = c := by
    obtain ⟨a, rfl⟩ := (Algebra.IsPushout.equiv D W C₀ C).surjective c
    clear hc
    induction a with
    | tmul x y =>
      obtain ⟨i, hi⟩ := hR.exists_mem x
      exact ⟨i, (⟨x, hi⟩ : R i) ⊗ₜ y, by rw [hρ, Algebra.IsPushout.equiv_tmul]⟩
    | add a a' h h' =>
      obtain ⟨i, b, hb⟩ := h
      obtain ⟨j, b', hb'⟩ := h'
      obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
      obtain ⟨d, hd⟩ := hmono hik b
      obtain ⟨d', hd'⟩ := hmono hjk b'
      exact ⟨k, d + d', by rw [map_add, map_add, hd, hd', hb, hb']⟩
  obtain ⟨i, a, rfl⟩ := hsurj
  have := hR.isDiscreteValuationRing i
  have := hR.isLocalHom i
  have := hR.flat i
  let _ : Algebra (R i ⊗[D] C₀) C := (ρ i).toRingHom.toAlgebra
  let _ : Algebra C₀ (R i ⊗[D] C₀) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (R i) C := ((algebraMap W C).comp (algebraMap (R i) W)).toAlgebra
  have : IsScalarTower (R i) W C := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (R i) (R i ⊗[D] C₀) C := .of_algebraMap_eq fun x ↦ by
    change _ = ρ i (x ⊗ₜ 1)
    rw [hρ, map_one, mul_one]
    rfl
  have : IsScalarTower C₀ (R i ⊗[D] C₀) C := .of_algebraMap_eq fun x ↦ by
    change _ = ρ i (1 ⊗ₜ x)
    rw [hρ, OneMemClass.coe_one, map_one, one_mul]
  have : IsScalarTower D (R i ⊗[D] C₀) C := .of_algebraMap_eq fun x ↦ ((ρ i).commutes x).symm
  have : Algebra.IsPushout (R i) W (R i ⊗[D] C₀) C :=
    (Algebra.IsPushout.comp_iff D (R i) C₀ (R i ⊗[D] C₀)).mp inferInstance
  have hrank (π : R i) (hπ : π ≠ 0) (w : W) (hw : w ∈ IsLocalRing.maximalIdeal W) :
      ∃ n, algebraMap (R i) W π ∣ w ^ n :=
    hR.exists_dvd_pow (fun h ↦ hπ (Subtype.ext h)) hw
  rcases exists_mul_eq_of_smooth_of_isPushout hrank ξ hξ a with ⟨s, hs, h⟩ | h
  · exact (hc s hs h).elim
  · exact h

end IsDiscreteUnion

end SectionConjecture.Standard.CoverSpecialization
