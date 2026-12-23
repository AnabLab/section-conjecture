import SectionConjecture.PartI.ConstantCharts

/-!
# Riemann–Roch spaces after extension of constants

For Corollary 9.4 (`cor:full`), compare the dimensions for multiples of
one pole divisor. Projection onto each coordinate of a basis of the new
constants preserves regularity on both charts of the parameter.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct
open TauCeti (riemannRochSpace)

noncomputable section

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]

private def coeff (φ : k →ₗ[K] K) : k ⊗[K] E →ₗ[K] E :=
  (TensorProduct.lid K E).toLinearMap.comp (φ.rTensor E)

private theorem coeff_tmul (φ : k →ₗ[K] K) (a : k) (x : E) :
    coeff φ (a ⊗ₜ[K] x) = φ a • x := by simp [coeff]

private theorem coeff_mul (φ : k →ₗ[K] K) (z : k ⊗[K] E) (x : E) :
    coeff φ (z * (1 ⊗ₜ[K] x)) = coeff φ z * x := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coeff_tmul, coeff_tmul,
      smul_mul_assoc]
  | add z w hz hw => rw [add_mul, map_add, hz, hw, map_add, add_mul]

variable [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- A parameter cannot become constant under extension of the constants. -/
theorem inc_transcendental (hL : IsCurveFunctionField k L) {x : E} (hx : Transcendental K x) :
    Transcendental k (inc (K := K) k L x) := by
  intro ha
  obtain ⟨a, ha⟩ := hL.algClosed _ ha
  rw [IsScalarTower.algebraMap_apply k (k ⊗[K] E) L] at ha
  have he : a ⊗ₜ[K] (1 : E) = (1 : k) ⊗ₜ[K] x :=
    IsFractionRing.injective (k ⊗[K] E) L ha
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : k) ≠ 0)
  have hc := congrArg (coeff φ) he
  rw [coeff_tmul, coeff_tmul, hφ, one_smul, ← Algebra.algebraMap_eq_smul_one] at hc
  exact hx (hc ▸ isAlgebraic_algebraMap (R := K) (φ a))

variable [CharZero K]

private theorem coeff_regular (hE : IsCurveFunctionField K E) (φ : k →ₗ[K] K)
    {x : E} (hx : Transcendental K x) {z : k ⊗[K] E}
    (h : algebraMap (k ⊗[K] E) L z ∈ chart k (inc (K := K) k L x)) :
    coeff φ z ∈ chart K x := by
  obtain ⟨w, hw⟩ := lift_regular hE hx h
  obtain rfl := (IsFractionRing.injective (k ⊗[K] E) L hw).symm
  clear h hw
  induction w using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, coeff_tmul]
    exact (chart K x).smul_mem b.property _
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

private theorem coeff_mem (hE : IsCurveFunctionField K E) (h : TauCeti.IsFunctionField K E)
    (h' : TauCeti.IsFunctionField k L) (x : Eˣ) (hx : Transcendental K (x : E)) (n : ℕ)
    (φ : k →ₗ[K] K) {z : k ⊗[K] E}
    (hz : algebraMap (k ⊗[K] E) L z ∈ riemannRochSpace
      (n • TauCeti.Divisor.poles h' (Units.map (inc (K := K) k L).toMonoidHom x))) :
    coeff φ z ∈ riemannRochSpace (n • TauCeti.Divisor.poles h x) := by
  rw [mem_poles] at hz ⊢
  refine ⟨coeff_regular hE φ hx hz.1, ?_⟩
  have hi : Transcendental K (x : E)⁻¹ := fun ha ↦ hx (by simpa using ha.inv)
  rw [div_eq_mul_inv, ← coeff_mul]
  apply coeff_regular (L := L) hE φ hi
  rw [map_mul, show algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] ((x : E) ^ n)⁻¹) =
      inc (K := K) k L ((x : E) ^ n)⁻¹ from rfl,
    map_inv₀, map_inv₀, map_pow, ← div_eq_mul_inv]
  exact hz.2

omit [CharZero K] in
private theorem dim_of_coeff (U : Submodule K E) (V : Submodule k L)
    (hu : ∀ a ∈ U, inc (K := K) k L a ∈ V)
    (hv : ∀ y ∈ V, ∃ z : k ⊗[K] E, algebraMap (k ⊗[K] E) L z = y ∧
      ∀ φ : k →ₗ[K] K, coeff φ z ∈ U) :
    Module.finrank k V = Module.finrank K U := by
  classical
  let f := (IsScalarTower.toAlgHom k (k ⊗[K] E) L).toLinearMap.comp (U.subtype.baseChange k)
  have hf : Function.Injective f := (IsFractionRing.injective (k ⊗[K] E) L).comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := k) U.subtype Subtype.val_injective)
  have hr : f.range = V := by
    refine le_antisymm (LinearMap.range_le_iff_comap.mpr ?_) ?_
    · refine top_unique ?_
      intro z htop
      clear htop
      change f z ∈ V
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        change algebraMap (k ⊗[K] E) L (a ⊗ₜ[K] (b : E)) ∈ V
        have h := V.smul_mem a (hu b b.property)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply k (k ⊗[K] E) L] at h
        change algebraMap _ L _ * algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] (b : E)) ∈ V at h
        rw [← map_mul] at h
        simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
    · intro y hy
      obtain ⟨z, rfl, hz⟩ := hv y hy
      let b := Module.Free.chooseBasis K k
      let c := TensorProduct.equivFinsuppOfBasisLeft b z
      have hc (i) : c i ∈ U := by
        dsimp only [c]
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
        exact hz (b.coord i)
      refine ⟨∑ i ∈ c.support, b i ⊗ₜ[K] (⟨c i, hc i⟩ : U), ?_⟩
      change algebraMap (k ⊗[K] E) L (U.subtype.baseChange k _) = _
      rw [map_sum]
      apply congrArg
      simp only [LinearMap.baseChange_tmul, Submodule.subtype_apply]
      exact (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b c).symm.trans
        ((TensorProduct.equivFinsuppOfBasisLeft b).symm_apply_apply z)
  rw [← hr, ← (LinearEquiv.ofInjective f hf).finrank_eq, Module.finrank_baseChange]

/-- Riemann–Roch spaces for every multiple of the pole divisor have the same
dimension after extension of constants. -/
theorem dim_poles (hE : IsCurveFunctionField K E) (h : TauCeti.IsFunctionField K E)
    (h' : TauCeti.IsFunctionField k L) (x : Eˣ) (hx : Transcendental K (x : E)) (n : ℕ) :
    TauCeti.Divisor.dim
        (n • TauCeti.Divisor.poles h' (Units.map (inc (K := K) k L).toMonoidHom x)) =
      TauCeti.Divisor.dim (n • TauCeti.Divisor.poles h x) := by
  rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
  apply dim_of_coeff
  · intro y hy
    rw [mem_poles] at hy ⊢
    have hh := inc_regular (k := k) (L := L) hy.2
    rw [map_div₀, map_pow, map_inv₀] at hh
    exact ⟨inc_regular hy.1, hh⟩
  · intro y hy
    obtain ⟨z, hz⟩ := lift_regular (k := k) (L := L) hE hx ((mem_poles _ _ _ _).mp hy).1
    refine ⟨_, hz, fun φ ↦ coeff_mem hE h h' x hx n φ ?_⟩
    rwa [hz]

end
end SectionConjecture.ConstantExtension
