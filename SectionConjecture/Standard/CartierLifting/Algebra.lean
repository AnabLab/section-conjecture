import Mathlib.RingTheory.RingHom.Flat
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import OAI.ArithmeticGeometry.Models.SpreadingOut.FiberRegularity
import SectionConjecture.Standard.ConnectedFibres.LocalCriterion

/-!
# Non-zero-divisors with flat quotient: lifting and base change

Two facts of commutative algebra on an `R`-algebra `A` with a non-zero-divisor `f` such that
`A ⧸ f` is flat over `R`, which are behind the deformation theory of relative effective Cartier
divisors:

* `isRegular_and_flat_of_lift`: any lift of `f` along a nilpotent thickening of the base has the
  same property, by the local criterion of flatness (The Stacks Project, Tag 051C);
* `isRegular_baseChange`: `f` stays a non-zero-divisor after any base change `R → D` (compare The
  Stacks Project, Tag 056Q).
-/

open TensorProduct
open OAI.ArithmeticGeometry.Models.SpreadingOut.FiberRegularity.Construction

namespace SectionConjecture.CartierLifting

universe u

/-- `(A ⧸ I) ⊗ M ≃ N` over `A ⧸ I`, for a surjection `φ : M → N` with kernel `I M`. -/
theorem exists_quotTensorEquiv {A : Type u} [CommRing A] (I : Ideal A) {M N : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module (A ⧸ I) N]
    [IsScalarTower A (A ⧸ I) N] (φ : M →ₗ[A] N) (hφ : Function.Surjective φ)
    (hk : LinearMap.ker φ = I • ⊤) :
    ∃ e : (A ⧸ I) ⊗[A] M ≃ₗ[A ⧸ I] N, ∀ m, e (1 ⊗ₜ m) = φ m := by
  let e₁ : (A ⧸ I) ⊗[A] M ≃ₗ[A] N :=
    (TensorProduct.quotTensorEquivQuotSMul M I).trans
      ((Submodule.quotEquivOfEq _ _ hk.symm).trans (φ.quotKerEquivOfSurjective hφ))
  refine ⟨e₁.extendScalarsOfSurjective Ideal.Quotient.mk_surjective, fun m => ?_⟩
  change e₁ (Ideal.Quotient.mk I 1 ⊗ₜ m) = φ m
  simp only [e₁, LinearEquiv.trans_apply]
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rfl

/-- `O ⧸ f` may be replaced by any quotient of `O` with kernel `(f)`. -/
theorem flat_quotient_iff {R O Q : Type u} [CommRing R] [CommRing O] [CommRing Q] (φ : R →+* O)
    (q : O →+* Q) (hq : Function.Surjective q) {f : O} (hk : RingHom.ker q = Ideal.span {f}) :
    ((Ideal.Quotient.mk (Ideal.span {f})).comp φ).Flat ↔ (q.comp φ).Flat := by
  let ε := (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hq)
  have h₁ : q = ε.toRingHom.comp (Ideal.Quotient.mk (Ideal.span {f})) := RingHom.ext fun _ => rfl
  have h₂ : Ideal.Quotient.mk (Ideal.span {f}) = ε.symm.toRingHom.comp q := RingHom.ext fun x => by
    rw [h₁]
    exact (ε.symm_apply_apply _).symm
  constructor <;> intro h
  · rw [h₁, RingHom.comp_assoc]
    exact h.comp (.of_bijective ε.bijective)
  · rw [h₂, RingHom.comp_assoc]
    exact h.comp (.of_bijective ε.symm.bijective)

/-- The case `B₀ = B ⧸ I` of `isRegular_and_flat_of_lift`. -/
theorem isRegular_and_flat_aux {B O O₀ Q₀ : Type u} [CommRing B] [CommRing O] [CommRing O₀]
    [CommRing Q₀] (I : Ideal B) (hI : IsNilpotent I) (p : B →+* O) (hp : p.Flat)
    (i : O →+* O₀) (hi : Function.Surjective i) (hik : RingHom.ker i = I.map p)
    (p₀ : B ⧸ I →+* O₀) (hc : ∀ b, i (p b) = p₀ (Ideal.Quotient.mk I b))
    (q : O₀ →+* Q₀) (hq : Function.Surjective q) (f : O) (hf : IsRegular (i f))
    (hqk : RingHom.ker q = Ideal.span {i f}) (hfl : (q.comp p₀).Flat) :
    IsRegular f ∧ ((Ideal.Quotient.mk (Ideal.span {f})).comp p).Flat := by
  let := p.toAlgebra
  let : Algebra (B ⧸ I) O₀ := p₀.toAlgebra
  let : Algebra (B ⧸ I) Q₀ := (q.comp p₀).toAlgebra
  let : Algebra B O₀ := (i.comp p).toAlgebra
  let : Algebra B Q₀ := ((q.comp i).comp p).toAlgebra
  have : IsScalarTower B (B ⧸ I) O₀ := .of_algebraMap_eq hc
  have : IsScalarTower B (B ⧸ I) Q₀ := .of_algebraMap_eq fun b => congrArg q (hc b)
  have : Module.Flat B O := hp
  have : Module.Flat (B ⧸ I) Q₀ := hfl
  let M := O ⧸ Ideal.span {f}
  have hsm (N : Ideal O) : (I • ⊤ : Submodule B (O ⧸ N)) =
      ((I.map p).map (Ideal.Quotient.mk N)).restrictScalars B := by
    rw [Ideal.smul_top_eq_map, Ideal.map_map]; rfl
  let φ : O →ₗ[B] O₀ := { toFun := i, map_add' := map_add i, map_smul' := fun b x => (by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl) }
  have hφk : LinearMap.ker φ = I • ⊤ := by
    rw [Ideal.smul_top_eq_map]
    ext x
    change i x = 0 ↔ x ∈ I.map p
    rw [← hik, RingHom.mem_ker]
  have hqi (x : O) : q (i x) = 0 ↔ ∃ y, i x = i f * y := by
    rw [← RingHom.mem_ker, hqk, Ideal.mem_span_singleton]; rfl
  let ψ' : M →+* Q₀ := Ideal.Quotient.lift _ (q.comp i) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact (hqi _).mpr ⟨i c, map_mul ..⟩
  let ψ : M →ₗ[B] Q₀ := { toFun := ψ', map_add' := map_add ψ', map_smul' := fun b x => (by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl) }
  have hψk : LinearMap.ker ψ = I • ⊤ := by
    rw [hsm]
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change q (i x) = 0 ↔ Ideal.Quotient.mk _ x ∈ (I.map p).map (Ideal.Quotient.mk (Ideal.span {f}))
    rw [hqi, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := hi y
      refine ⟨x - f * y, ?_, ?_⟩
      · rw [← hik, RingHom.mem_ker, map_sub, map_mul, hy, sub_self]
      · rw [map_sub, sub_eq_self, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
    · rintro ⟨z, hz, e⟩
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at e
      obtain ⟨c, hc⟩ := e
      rw [← hik, RingHom.mem_ker] at hz
      refine ⟨-i c, ?_⟩
      have := congrArg i hc
      rw [map_sub, map_mul, hz, zero_sub] at this
      rw [mul_neg, ← this, neg_neg]
  obtain ⟨e₁, he₁⟩ := exists_quotTensorEquiv I φ hi hφk
  obtain ⟨e₂, -⟩ := exists_quotTensorEquiv I ψ (fun y => by
    obtain ⟨y, rfl⟩ := hq y
    obtain ⟨y, rfl⟩ := hi y
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩) hψk
  have : Module.Flat (B ⧸ I) ((B ⧸ I) ⊗[B] M) := .of_linearEquiv e₂
  let j : O →ₗ[B] O := LinearMap.mulLeft B f
  let π : O →ₗ[B] M := (Ideal.Quotient.mkₐ B _).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hjq : Function.Exact j π := fun y => by
    change Ideal.Quotient.mk _ y = 0 ↔ ∃ x, f * x = y
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have hj : Function.Injective (j.lTensor (B ⧸ I)) := by
    have key (x : (B ⧸ I) ⊗[B] O) : e₁ (j.lTensor _ x) = i f * e₁ x := by
      induction x with
      | add x y hx hy => rw [map_add, map_add, map_add, mul_add, hx, hy]
      | tmul c x =>
        have (y : O) : e₁ (c ⊗ₜ y) = c • i y := by
          rw [show c ⊗ₜ[B] y = c • ((1 : B ⧸ I) ⊗ₜ[B] y) by rw [smul_tmul', smul_eq_mul, mul_one],
            map_smul, he₁]; rfl
        rw [LinearMap.lTensor_tmul, this, this]
        change c • i (f * x) = _
        rw [map_mul, mul_smul_comm]
    intro x y hxy
    exact e₁.injective (hf.left (by simpa only [key] using congrArg e₁ hxy))
  obtain ⟨n, hn⟩ := hI
  have all (N : Type u) [AddCommGroup N] [Module B N] : Function.Injective (j.lTensor N) :=
    Standard.ConnectedFibres.lTensor_injective_of_pow hjq hπ I hj n N (by
      rw [hn, Ideal.zero_eq_bot, Submodule.bot_smul])
  refine ⟨isRegular_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_right.mpr ?_), ?_⟩
  · intro x hx
    have := @all B _ _ ((1 : B) ⊗ₜ x) 0 (by
      rw [LinearMap.lTensor_tmul, map_zero]
      change (1 : B) ⊗ₜ[B] (f * x) = 0
      rw [mul_comm, hx, tmul_zero])
    simpa using congrArg (TensorProduct.lid B O) this
  · change Module.Flat B M
    refine Module.Flat.iff_rTensor_injective'.mpr fun J => ?_
    exact Standard.ConnectedFibres.rTensor_injective_of_lTensor_injective
      (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective hjq hπ
      (Module.Flat.rTensor_preserves_injective_linearMap _ J.injective_subtype) (all _)

/-- **Lifting a non-zero-divisor with flat quotient along a nilpotent thickening.** Let `B → B₀` be
a surjection with nilpotent kernel, `O` a flat `B`-algebra and `O₀ = O ⊗ B₀`. If the image of
`f ∈ O` in `O₀` is regular and `Q₀ = O₀ ⧸ f` is flat over `B₀`, then `f` is regular and `O ⧸ f`
is flat over `B`. -/
theorem isRegular_and_flat_of_lift {B B₀ O O₀ Q₀ : Type u} [CommRing B] [CommRing B₀] [CommRing O]
    [CommRing O₀] [CommRing Q₀] (g : B →+* B₀) (hg : Function.Surjective g)
    (hI : IsNilpotent (RingHom.ker g)) (p : B →+* O) (hp : p.Flat)
    (i : O →+* O₀) (hi : Function.Surjective i) (hik : RingHom.ker i = (RingHom.ker g).map p)
    (p₀ : B₀ →+* O₀) (hc : ∀ b, i (p b) = p₀ (g b))
    (q : O₀ →+* Q₀) (hq : Function.Surjective q) (f : O) (hf : IsRegular (i f))
    (hqk : RingHom.ker q = Ideal.span {i f}) (hfl : (q.comp p₀).Flat) :
    IsRegular f ∧ ((Ideal.Quotient.mk (Ideal.span {f})).comp p).Flat := by
  let e := RingHom.quotientKerEquivOfSurjective hg
  refine isRegular_and_flat_aux (RingHom.ker g) hI p hp i hi hik (p₀.comp e.toRingHom)
    (fun b => hc b) q hq f hf hqk ?_
  rw [← RingHom.comp_assoc]
  exact (RingHom.Flat.of_bijective e.bijective).comp hfl

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- A non-zero-divisor with flat quotient stays one after base change: `f ∈ A` is regular, `A ⧸ f`
is flat over `R`, `P = A₀ ⊗ D` with `A` a localization of the `R`-algebra `A₀`, and `O` is a flat
`P`-algebra that receives `A`. -/
theorem isRegular_baseChange {R A₀ A D P O : Type u} [CommRing R] [CommRing A₀] [CommRing A]
    [CommRing D] [CommRing P] [CommRing O] [Algebra R A₀] [Algebra R D] [Algebra A₀ P]
    [Algebra D P] [Algebra R P] [IsScalarTower R A₀ P] [IsScalarTower R D P]
    [Algebra.IsPushout R D A₀ P] [Algebra A₀ A] [Algebra P O] [Algebra A O] [Algebra A₀ O]
    [IsScalarTower A₀ A O] [IsScalarTower A₀ P O] [Module.Flat P O]
    (S : Submonoid A₀) [IsLocalization S A] (f : A) (hf : IsRegular f)
    (hfl : ((Ideal.Quotient.mk (Ideal.span {f})).comp (algebraMap A₀ A |>.comp
      (algebraMap R A₀))).Flat) :
    IsRegular (algebraMap A O f) := by
  let : Algebra R A := ((algebraMap A₀ A).comp (algebraMap R A₀)).toAlgebra
  have : IsScalarTower R A₀ A := .of_algebraMap_eq fun _ => rfl
  let N := P ⊗[A₀] A
  let : Algebra N O := (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom A₀ P O)
    (IsScalarTower.toAlgHom A₀ A O) fun _ _ => .all _ _).toAlgebra
  have : IsScalarTower P N O := .of_algebraMap_eq fun x => by
    change _ = (Algebra.TensorProduct.lift _ _ _) (x ⊗ₜ 1)
    simp
  have hf' : algebraMap N O (1 ⊗ₜ f) = algebraMap A O f := by
    change (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ f) = _
    simp
  have : Module.Flat N O :=
    (Module.flat_iff_of_isLocalization (R := P) N (Algebra.algebraMapSubmonoid P S) O).mpr
      inferInstance
  have : IsScalarTower R P N := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A₀ N, IsScalarTower.algebraMap_eq A₀ P N, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R A₀ P])
  have : IsScalarTower R A N := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A₀ N, IsScalarTower.algebraMap_eq A₀ A N, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R A₀ A])
  have : IsScalarTower R D N := .of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R P N, IsScalarTower.algebraMap_eq D P N, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq R D P])
  have hpo : Algebra.IsPushout R D A N := by
    have h1 : Algebra.IsPushout R A₀ D P := .symm inferInstance
    have h2 : Algebra.IsPushout A₀ A P N := .symm inferInstance
    exact .symm ((Algebra.IsPushout.comp_iff (T' := N) (S' := P) R A₀ D).mpr h2)
  have : Module.Flat R (A ⧸ Ideal.span {f}) := hfl
  have key := OAI.ArithmeticGeometry.Models.SpreadingOut.FiberRegularity.Construction.tensor_mul_injective_of_flat_quotient R A D f hf.left
  let e := Algebra.IsPushout.equiv R D A N
  have he : e (1 ⊗ₜ f) = 1 ⊗ₜ f := by
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]; rfl
  have hr : IsRegular (1 ⊗ₜ f : N) := by
    refine (isLeftRegular_iff_isRegular).mp fun x y hxy => ?_
    apply e.symm.injective
    apply key
    apply e.injective
    simpa only [map_mul, he, AlgEquiv.apply_symm_apply] using hxy
  rw [← hf']
  refine (isLeftRegular_iff_isRegular).mp fun x y hxy => ?_
  refine Module.Flat.isSMulRegular_of_isRegular (M := O) hr ?_
  simpa only [Algebra.smul_def] using hxy

end SectionConjecture.CartierLifting
