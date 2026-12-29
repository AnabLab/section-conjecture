import SectionConjecture.LogBound.PlaneAnchor.CentralCone
import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-!
# Detecting the graph classes in rational component coordinates
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies

/-- Rows that read a separating family of rational functionals on the restricted
Betti classes detect the kernel of restriction after complexification. -/
private theorem restriction_kernel [Cell.HBFinite] {R : Type} [CommRing R]
    {X Y : Cell (SchFT R)} {pt : (Sp R).pt ℂ} (φ : Y ⟶ X) {c G I : Type} [Fintype c]
    [Fintype I] (b : Module.Basis c ℚ (X.HB pt ℚ 1)) (A : Matrix (G ⊕ I ⊕ G) c ℚ)
    (u : Y.HB pt ℚ 1 →ₗ[ℚ] (I → ℚ)) (sep : Function.Injective u)
    (rows : ∀ i k, A (.inr (.inl i)) k = u (pullB pt ℚ 1 φ (b k)) i) :
    ∀ v, v ∈ LinearMap.ker ((pullB pt ℂ 1 φ).comp (betti b)) ↔
      ∀ i : I, (A.map (algebraMap ℚ ℂ) *ᵥ v) (.inr (.inl i)) = 0 := by
  intro v
  let e := Module.finBasis ℚ (Y.HB pt ℚ 1)
  let E := Y.castBasis pt 1 ℚ ℂ e
  let U : Matrix I (Fin (Module.finrank ℚ (Y.HB pt ℚ 1))) ℚ := Matrix.of fun i j => u (e j) i
  have hUe (z : Y.HB pt ℚ 1) (i : I) : u z i = ∑ j, U i j * e.repr z j := by
    conv_lhs => rw [← e.sum_repr z]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hU : Function.Injective U.mulVec := by
    intro x y hxy
    have hz (z) : U *ᵥ z = u (e.equivFun.symm z) := by
      ext i
      rw [hUe, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      rfl
    rw [hz, hz] at hxy
    exact e.equivFun.symm.injective (sep hxy)
  have hUC := (Matrix.injective_mulVec_map_iff U (algebraMap ℚ ℂ)).mpr hU
  set w := pullB pt ℂ 1 φ (betti b v) with hw
  have hcast (k) : pullB pt ℂ 1 φ (X.castB pt 1 ℚ ℂ (b k)) =
      Y.castB pt 1 ℚ ℂ (pullB pt ℚ 1 φ (b k)) :=
    (Cell.coeffB_pullB pt 1 φ (algebraMap ℚ ℂ) (b k)).symm
  have hwj (j) : E.repr w j =
      ∑ k, v k * algebraMap ℚ ℂ (e.repr (pullB pt ℚ 1 φ (b k)) j) := by
    rw [hw, betti, Fintype.linearCombination_apply, map_sum]
    simp only [map_smul, hcast, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, E, Cell.castBasis_repr]
  have key (i : I) : (A.map (algebraMap ℚ ℂ) *ᵥ v) (.inr (.inl i)) =
      (U.map (algebraMap ℚ ℂ) *ᵥ E.equivFun w) i := by
    simp only [mulVec, dotProduct, Matrix.map_apply, Module.Basis.equivFun_apply, hwj, rows, hUe,
      map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [key, LinearMap.mem_ker, LinearMap.comp_apply, ← hw]
  constructor
  · intro h i
    rw [h, map_zero, mulVec_zero, Pi.zero_apply]
  · intro h
    have h0 : U.map (algebraMap ℚ ℂ) *ᵥ E.equivFun w = U.map (algebraMap ℚ ℂ) *ᵥ 0 := by
      ext i
      rw [h i, mulVec_zero, Pi.zero_apply]
    exact E.equivFun.injective ((hUC h0).trans (map_zero _).symm)

/-- The component coordinates of the rational collapse read restriction
to the normalization by a separating family of linear functionals.
They therefore test its kernel also after complexification. -/
theorem component_restriction [Cell.HBFinite] {H : Hall} (J : CentralCone H) (s : H.Mark)
    {G I : Type} [Fintype I] (A : Matrix (G ⊕ I ⊕ G) J.c ℚ)
    (u : (single J.C).HB (H.seat (H.loc s)) ℚ 1 →ₗ[ℚ] (I → ℚ))
    (sep : Function.Injective u)
    (rows : ∀ i k, A (.inr (.inl i)) k =
      u (pullB (H.seat (H.loc s)) ℚ 1 (inCone J.g) (J.m.b s k)) i) :
    ∀ v, v ∈ LinearMap.ker ((pullB (H.seat (H.loc s)) ℂ 1 (inCone J.g)).comp
      (betti (J.m.b s))) ↔
      ∀ i : I, (A.map (algebraMap ℚ ℂ) *ᵥ v) (.inr (.inl i)) = 0 :=
  restriction_kernel (inCone J.g) (J.m.b s) A u sep rows

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone
