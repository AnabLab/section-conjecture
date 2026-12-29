import SectionConjecture.Standard.ConnectedFibres.LocalCriterion
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# The fibrewise criterion for relative effective Cartier divisors (#2341)

Let `A → S` be a flat local homomorphism and `s ∈ S` an element that is a non-zero-divisor on the
closed fibre `S ⧸ m_A S`. Under a finiteness hypothesis, `s` is a non-zero-divisor on `S` and
`S ⧸ s` is flat over `A` (The Stacks Project, Tag 062Y; for Noetherian rings this is Tag 00MF).

* `noetherian`: the criterion for Noetherian `A` and `S`. It follows from the local criterion of
  flatness (`ConnectedFibres.flat_of_flat_quotient`).
* `fibrewise`: the criterion for an arbitrary `A`, if `S` is a local ring of `A ⊗_R B` with `B` flat
  and of finite type over a Noetherian ring `R`. The element comes from `A' ⊗_R B`, where `A'` is a
  local ring of a finitely generated `R`-subalgebra of `A`. The hypothesis descends to this
  Noetherian stage, as the map of closed fibres is faithfully flat (`descent`), and the conclusion
  ascends to `A` by base change (`ascent`).
* `fibrewise_or_quasiFinite`: if the closed fibre is reduced and `S ⧸ s` is quasi-finite over `A`,
  then `s` is a non-zero-divisor on the closed fibre, unless this fibre is quasi-finite, that is,
  an isolated point.
-/

open TensorProduct IsLocalRing

namespace SectionConjecture.Standard.FibrewiseCartier

universe u

attribute [local instance] Algebra.TensorProduct.rightAlgebra
/-- `1 ⊗ y` vanishes in `A ⧸ J ⊗ S` iff `y ∈ J S`. -/
theorem one_tmul_eq_zero_iff {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    (J : Ideal A) (y : S) : (1 : A ⧸ J) ⊗ₜ[A] y = 0 ↔ y ∈ J.map (algebraMap A S) := by
  rw [← (quotTensorEquivQuotSMul S J).map_eq_zero_iff]
  have : quotTensorEquivQuotSMul S J (1 ⊗ₜ[A] y) = Submodule.Quotient.mk y := by simp
  rw [this, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map]
  rfl

/-- Multiplication by `s` is injective on `A ⧸ J ⊗ S` iff it is so on `S ⧸ J S`. -/
theorem lTensor_mul_injective_iff {A S : Type u} [CommRing A] [CommRing S] [Algebra A S]
    (J : Ideal A) (s : S) :
    Function.Injective ((LinearMap.mulLeft A s).lTensor (A ⧸ J)) ↔
      ∀ y : S, s * y ∈ J.map (algebraMap A S) → y ∈ J.map (algebraMap A S) := by
  have h0 (y : S) := one_tmul_eq_zero_iff J y
  have h1 (z : (A ⧸ J) ⊗[A] S) : ∃ y, z = 1 ⊗ₜ y := by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (quotTensorEquivQuotSMul S J z)
    refine ⟨y, (quotTensorEquivQuotSMul S J).injective ?_⟩
    rw [← hy]
    simp
  constructor
  · intro h y hy
    rw [← h0] at hy ⊢
    exact h (by simpa using hy)
  · intro h
    refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_
    obtain ⟨y, rfl⟩ := h1 z
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, h0] at hz
    exact (h0 y).mpr (h y hz)

/-- The fibrewise criterion for Noetherian local rings (The Stacks Project, Tag 00MF). -/
theorem noetherian {A S : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    [Module.Flat A S] (s : S)
    (h : ∀ y : S, s * y ∈ (maximalIdeal A).map (algebraMap A S) →
      y ∈ (maximalIdeal A).map (algebraMap A S)) :
    IsSMulRegular S s ∧ Module.Flat A (S ⧸ Ideal.span {s}) := by
  let I := maximalIdeal A
  let q : S →ₗ[A] S ⧸ Ideal.span {s} := (Ideal.Quotient.mkₐ A _).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hjq : Function.Exact (LinearMap.mulLeft A s) q := fun y ↦ by
    change Ideal.Quotient.mk _ y = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  have hfl (M : Type u) [AddCommGroup M] [Module A M] : Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] M) := by
    let := Ideal.Quotient.field I
    infer_instance
  have h' := (lTensor_mul_injective_iff I s).mpr h
  have hIS : I.map (algebraMap A S) ≤ maximalIdeal S :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A S)).out 1 3).mp ‹_›
  constructor
  · refine (isSMulRegular_iff_right_eq_zero_of_smul).mpr fun y hy ↦ ?_
    have hy' (n : ℕ) : y ∈ I.map (algebraMap A S) ^ n := by
      rw [← Ideal.map_pow]
      refine (lTensor_mul_injective_iff (I ^ n) s).mp
        (ConnectedFibres.lTensor_injective_of_pow hjq hq I h' n _ ?_) y ?_
      · rw [← Submodule.range_mkQ (I ^ n), ← Submodule.map_top, ← Submodule.map_smul'']
        exact LinearMap.le_ker_iff_map.mp (by simp)
      · rw [← smul_eq_mul, hy]; exact zero_mem _
    have h2 := Ideal.iInf_pow_eq_bot_of_isLocalRing (I.map (algebraMap A S))
      (fun h ↦ (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (h ▸ hIS)))
    exact (Submodule.mem_bot S).mp (h2 ▸ (Submodule.mem_iInf _).mpr hy')
  · by_cases hs : IsUnit s
    · have : Subsingleton (S ⧸ Ideal.span {s}) :=
        Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hs)
      infer_instance
    have : Nontrivial (S ⧸ Ideal.span {s}) :=
      Ideal.Quotient.nontrivial_iff.mpr (mt Ideal.span_singleton_eq_top.mp hs)
    have : IsLocalRing (S ⧸ Ideal.span {s}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    refine ConnectedFibres.flat_of_flat_quotient hjq hq I h' (S ⧸ Ideal.span {s}) ?_
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.map_le_iff_le_comap]
    intro a ha hu
    have h3 : algebraMap A S a ∈ maximalIdeal S := hIS (Ideal.mem_map_of_mem _ ha)
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {s})) :=
      .of_surjective _ Ideal.Quotient.mk_surjective
    exact h3 (isUnit_of_map_unit (Ideal.Quotient.mk (Ideal.span {s})) _ hu)

/-- Flatness passes to the other side of a pushout square. -/
theorem flat_of_isPushout {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [h : Algebra.IsPushout R S R' S']
    [Module.Flat R R'] : Module.Flat S S' :=
  Module.Flat.isBaseChange R S R' S' h.out

/-- Flatness of `R₁ → R₂` is inherited by `R₁ ⊗ P → R₂ ⊗ P`. -/
theorem flat_between {R R₁ R₂ P P₁ P₂ : Type u} [CommRing R] [CommRing R₁] [CommRing R₂]
    [CommRing P] [CommRing P₁] [CommRing P₂] [Algebra R R₁] [Algebra R₁ R₂] [Algebra R R₂]
    [Algebra R P] [Algebra R P₁] [Algebra R P₂] [Algebra R₁ P₁] [Algebra P P₁]
    [Algebra R₂ P₂] [Algebra P P₂] [Algebra P₁ P₂]
    [IsScalarTower R R₁ R₂] [IsScalarTower R R₁ P₁] [IsScalarTower R P P₁]
    [IsScalarTower R R₂ P₂] [IsScalarTower R P P₂] [IsScalarTower P P₁ P₂] [IsScalarTower R P₁ P₂]
    [Algebra.IsPushout R R₁ P P₁] [h : Algebra.IsPushout R R₂ P P₂] [Module.Flat R₁ R₂]
    (hc : ∀ x : R₁, algebraMap R₂ P₂ (algebraMap R₁ R₂ x) = algebraMap P₁ P₂ (algebraMap R₁ P₁ x)) :
    Module.Flat P₁ P₂ := by
  let : Algebra R₁ P₂ := ((algebraMap R₂ P₂).comp (algebraMap R₁ R₂)).toAlgebra
  have : IsScalarTower R₁ R₂ P₂ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₁ P₁ P₂ := .of_algebraMap_eq hc
  have : Algebra.IsPushout R₁ R₂ P₁ P₂ := (Algebra.IsPushout.comp_iff R R₁ P P₁).mp h
  have : Algebra.IsPushout R₁ P₁ R₂ P₂ := this.symm
  exact flat_of_isPushout (R := R₁) (S := P₁) (R' := R₂)

variable {A' A S' C S : Type u} [CommRing A'] [CommRing A] [CommRing S'] [CommRing C] [CommRing S]
  [Algebra A' A] [Algebra A' S'] [Algebra A' C] [Algebra A C] [Algebra S' C]
  [IsScalarTower A' A C] [IsScalarTower A' S' C]
  [Algebra A S] [Algebra S' S] [Algebra C S] [IsScalarTower A C S] [IsScalarTower S' C S]

/-- The conclusion of the criterion passes from `S'` over `A'` to a flat algebra `S` over the base
change `C = A ⊗ S'`. -/
theorem ascent [Algebra.IsPushout A' A S' C] [Module.Flat C S] {s' : S'} (hs : IsSMulRegular S' s')
    [Module.Flat A' (S' ⧸ Ideal.span {s'})] :
    IsSMulRegular S (algebraMap S' S s') ∧
      Module.Flat A (S ⧸ Ideal.span {algebraMap S' S s'}) := by
  let Q' := S' ⧸ Ideal.span {s'}
  let q : S' →ₗ[A'] Q' := (Ideal.Quotient.mkₐ A' _).toLinearMap
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hjq : Function.Exact (LinearMap.mulLeft A' s') q := fun y ↦ by
    change Ideal.Quotient.mk _ y = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
  constructor
  · rw [IsScalarTower.algebraMap_apply S' C S]
    refine IsSMulRegular.of_flat (S := S) (x := algebraMap S' C s') ?_
    have h1 := LinearMap.lTensor_injective_of_exact_of_flat q hq
      (LinearMap.mulLeft A' s') hs hjq A
    let e := Algebra.IsPushout.equiv A' A S' C
    have h2 (z : A ⊗[A'] S') :
        e ((LinearMap.mulLeft A' s').lTensor A z) = algebraMap S' C s' * e z := by
      induction z with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
      | tmul a y =>
        rw [LinearMap.lTensor_tmul, Algebra.IsPushout.equiv_tmul, Algebra.IsPushout.equiv_tmul,
          LinearMap.mulLeft_apply, map_mul]
        ring
    intro x y hxy
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    exact congrArg e (h1 (e.injective ((h2 x).trans (hxy.trans (h2 y).symm))))
  · let Q := S' ⧸ Ideal.span {s'}
    let f : C ⊗[S'] Q →ₐ[C] S ⊗[S'] Q := Algebra.TensorProduct.map (Algebra.ofId C S) (.id S' Q)
    let : Algebra (C ⊗[S'] Q) (S ⊗[S'] Q) := f.toRingHom.toAlgebra
    have t1 : IsScalarTower C (C ⊗[S'] Q) (S ⊗[S'] Q) := .of_algHom f
    have t2 : IsScalarTower Q (C ⊗[S'] Q) (S ⊗[S'] Q) := .of_algebraMap_eq fun x ↦ by
      change (1 : S) ⊗ₜ x = f (1 ⊗ₜ x)
      simp [f]
    have t3 : IsScalarTower S' (C ⊗[S'] Q) (S ⊗[S'] Q) := .of_algHom (f.restrictScalars S')
    have hf : Module.Flat (C ⊗[S'] Q) (S ⊗[S'] Q) :=
      flat_between (R := S') (R₁ := C) (R₂ := S) (P := Q) fun x ↦ by
        change (algebraMap C S x) ⊗ₜ[S'] (1 : Q) = f (x ⊗ₜ 1)
        simp [f, Algebra.ofId_apply]
    have t4 : IsScalarTower A' S' Q := inferInstance
    have t5 : IsScalarTower A' Q (C ⊗[S'] Q) := .of_algebraMap_eq fun x ↦ by
      change algebraMap A' C x ⊗ₜ[S'] (1 : Q) = 1 ⊗ₜ algebraMap A' Q x
      rw [IsScalarTower.algebraMap_apply A' S' C, IsScalarTower.algebraMap_apply A' S' Q,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
    have h1 : Algebra.IsPushout A' A Q (C ⊗[S'] Q) := by
      have : Algebra.IsPushout A' S' A C := ‹Algebra.IsPushout A' A S' C›.symm
      have : Algebra.IsPushout S' Q C (C ⊗[S'] Q) := .symm inferInstance
      exact ((Algebra.IsPushout.comp_iff A' S' A C).mpr this).symm
    have h2 : Module.Flat A (C ⊗[S'] Q) := flat_of_isPushout (R := A') (R' := Q)
    have t6 : IsScalarTower A (C ⊗[S'] Q) (S ⊗[S'] Q) := .of_algHom (f.restrictScalars A)
    have h3 : Module.Flat A (S ⊗[S'] Q) := Module.Flat.trans A (C ⊗[S'] Q) _
    have e := (Ideal.quotientEquivAlgOfEq A (I := Ideal.span {algebraMap S' S s'})
      (J := (Ideal.span {s'}).map (algebraMap S' S))
      (by rw [Ideal.map_span, Set.image_singleton])).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (Ideal.span {s'})).restrictScalars A)
    exact .of_linearEquiv e.toLinearEquiv

/-- If `S` is flat over `C = A ⊗ S'` and all maps are local, then `S' ⧸ m_{A'} S' → S ⧸ m_A S` is
injective: it is flat, being a composite of base changes of flat maps, and local. -/
theorem descent [Algebra.IsPushout A' A S' C] [Module.Flat C S] [IsLocalRing A'] [IsLocalRing A]
    [IsLocalRing S'] [IsLocalRing S] [IsLocalHom (algebraMap A' A)] [IsLocalHom (algebraMap A S)]
    [IsLocalHom (algebraMap A' S')] [IsLocalHom (algebraMap S' S)] (y : S')
    (hy : algebraMap S' S y ∈ (maximalIdeal A).map (algebraMap A S)) :
    y ∈ (maximalIdeal A').map (algebraMap A' S') := by
  let k' := ResidueField A'
  let k := ResidueField A
  -- `D → E → K` are the closed fibres of `S'`, of `C` and of `S`
  let D := k' ⊗[A'] S'
  let E := k ⊗[A] C
  let K := k ⊗[A] S
  have a1 : IsScalarTower A' A E := inferInstance
  let : Algebra S' E := ((algebraMap C E).comp (algebraMap S' C)).toAlgebra
  have a2 : IsScalarTower S' C E := .of_algebraMap_eq fun _ ↦ rfl
  have a3 : IsScalarTower A' C E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A' A C, ← IsScalarTower.algebraMap_apply A C E]; rfl
  have a4 : IsScalarTower A' S' E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A' C E, IsScalarTower.algebraMap_apply A' S' C]; rfl
  have a5 : IsScalarTower A' k E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A' A E, IsScalarTower.algebraMap_apply A' A k,
      ← IsScalarTower.algebraMap_apply A k E]
  have a6 : IsScalarTower k' k E := inferInstance
  have a7 : IsScalarTower A' k' E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A' k E, IsScalarTower.algebraMap_apply A' k' k]; rfl
  let f1 : D →ₐ[k'] E := Algebra.TensorProduct.lift (Algebra.ofId k' E)
    (IsScalarTower.toAlgHom A' S' E) fun _ _ ↦ .all _ _
  let : Algebra D E := f1.toRingHom.toAlgebra
  have t1 : IsScalarTower A' D E := .of_algHom (f1.restrictScalars A')
  have t2 : IsScalarTower S' D E := .of_algebraMap_eq fun x ↦ by
    refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul ..).symm
    rw [map_one, one_mul]
    rfl
  have hE : Algebra.IsPushout A' k S' E := by
    have h1 : Algebra.IsPushout A k C E := inferInstance
    exact (Algebra.IsPushout.comp_iff A' A S' C).mpr h1
  have hf1 : Module.Flat D E :=
    flat_between (R := A') (R₁ := k') (R₂ := k) (P := S') fun x ↦ by
      refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul ..).symm
      rw [map_one, mul_one]
      rfl
  let f2 : E →ₐ[k] K := Algebra.TensorProduct.map (.id k k) (IsScalarTower.toAlgHom A C S)
  let : Algebra E K := f2.toRingHom.toAlgebra
  have t3 : IsScalarTower A E K := .of_algHom (f2.restrictScalars A)
  have t4 : IsScalarTower k E K := .of_algHom f2
  have hf2 : Module.Flat E K :=
    flat_between (R := A) (R₁ := C) (R₂ := S) (P := k) fun x ↦ rfl
  let : Algebra D K := ((algebraMap E K).comp (algebraMap D E)).toAlgebra
  have t5 : IsScalarTower D E K := .of_algebraMap_eq fun _ ↦ rfl
  have hf : Module.Flat D K := Module.Flat.trans D E K
  have hK (x : S) : algebraMap S K x = 1 ⊗ₜ x := rfl
  have hDs : Function.Surjective (algebraMap S' D) :=
    TensorProduct.mk_surjective _ _ _ residue_surjective
  have hKs : Function.Surjective (algebraMap S K) :=
    TensorProduct.mk_surjective _ _ _ residue_surjective
  have hcomm (x : S') :
      algebraMap D K (algebraMap S' D x) = algebraMap S K (algebraMap S' S x) := by
    rw [IsScalarTower.algebraMap_apply D E K, ← IsScalarTower.algebraMap_apply S' D E,
      IsScalarTower.algebraMap_apply S' C E, IsScalarTower.algebraMap_apply S' C S]
    rfl
  have l1 : IsLocalRing D := inferInstanceAs (IsLocalRing (ResidueField A' ⊗[A'] S'))
  have l2 : IsLocalRing K := inferInstanceAs (IsLocalRing (ResidueField A ⊗[A] S))
  have l3 : IsLocalHom (algebraMap S K) := .of_surjective _ hKs
  have l4 : IsLocalHom (algebraMap D K) := ⟨fun a ha ↦ by
    obtain ⟨a, rfl⟩ := hDs a
    rw [hcomm] at ha
    exact (isUnit_of_map_unit _ _ (isUnit_of_map_unit _ _ ha)).map _⟩
  have hff : Module.FaithfullyFlat D K := .of_flat_of_isLocalHom
  rw [← one_tmul_eq_zero_iff] at hy ⊢
  exact FaithfulSMul.algebraMap_injective D K (((hcomm y).trans hy).trans (map_zero _).symm)

/-- The criterion over a Noetherian model `A' → B'` of the situation. -/
theorem of_noetherian_model {A' A B' C S : Type u} [CommRing A'] [CommRing A] [CommRing B']
    [CommRing C] [CommRing S] [Algebra A' A] [Algebra A' B'] [Algebra A' C] [Algebra A C]
    [Algebra B' C] [IsScalarTower A' A C] [IsScalarTower A' B' C] [Algebra A S] [Algebra C S]
    [IsScalarTower A C S] [Algebra.IsPushout A' A B' C] [Module.Flat C S] [IsNoetherianRing A']
    [IsNoetherianRing B'] [IsLocalRing A'] [IsLocalRing A] [IsLocalRing S] [Module.Flat A' B']
    [IsLocalHom (algebraMap A' A)] [IsLocalHom (algebraMap A S)] (b : B')
    (h : ∀ y : S, algebraMap C S (algebraMap B' C b) * y ∈
      (maximalIdeal A).map (algebraMap A S) → y ∈ (maximalIdeal A).map (algebraMap A S)) :
    IsSMulRegular S (algebraMap C S (algebraMap B' C b)) ∧
      Module.Flat A (S ⧸ Ideal.span {algebraMap C S (algebraMap B' C b)}) := by
  let : Algebra B' S := ((algebraMap C S).comp (algebraMap B' C)).toAlgebra
  have a1 : IsScalarTower B' C S := .of_algebraMap_eq fun _ ↦ rfl
  let P := (maximalIdeal S).comap (algebraMap B' S)
  let S' := Localization.AtPrime P
  let f : S' →+* S := IsLocalization.lift (M := P.primeCompl) (g := algebraMap B' S)
    fun y ↦ by_contra fun hu ↦ y.2 hu
  let : Algebra S' S := f.toAlgebra
  have a2 : IsScalarTower B' S' S := .of_algebraMap_eq fun x ↦
    (IsLocalization.lift_eq (M := P.primeCompl) _ x).symm
  let C' := C ⊗[B'] S'
  let g : C' →ₐ[C] S := Algebra.TensorProduct.lift (Algebra.ofId C S)
    (IsScalarTower.toAlgHom B' S' S) fun _ _ ↦ .all _ _
  let : Algebra C' S := g.toRingHom.toAlgebra
  have a3 : IsScalarTower C C' S := .of_algHom g
  have a4 : IsScalarTower S' C' S := .of_algebraMap_eq fun x ↦ by
    refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul ..).symm
    rw [map_one, one_mul]
    rfl
  have a5 : IsScalarTower A C' S := .of_algHom (g.restrictScalars A)
  have a6 : IsScalarTower A' S' C' := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A' B' S', ← IsScalarTower.algebraMap_apply B' S' C',
      IsScalarTower.algebraMap_apply B' C C', ← IsScalarTower.algebraMap_apply A' B' C]
    rfl
  have h1 : Algebra.IsPushout A' S' A C' := by
    have : Algebra.IsPushout A' B' A C := ‹Algebra.IsPushout A' A B' C›.symm
    have : Algebra.IsPushout B' S' C C' := .symm inferInstance
    exact (Algebra.IsPushout.comp_iff A' B' A C).mpr this
  have h1 := h1.symm
  have h2 : Module.Flat C' S :=
    (Module.flat_iff_of_isLocalization C' (Algebra.algebraMapSubmonoid C P.primeCompl) S).mpr ‹_›
  have h3 : IsNoetherianRing S' := IsLocalization.isNoetherianRing P.primeCompl _ ‹_›
  have h4 : Module.Flat A' S' := Module.Flat.trans A' B' S'
  have h5 : IsLocalHom (algebraMap S' S) := ⟨fun x hx ↦ by
    obtain ⟨⟨b, c⟩, hb⟩ := IsLocalization.surj P.primeCompl x
    have h7 : IsUnit (algebraMap B' S' c) := IsLocalization.map_units S' c
    have h8 : IsUnit (algebraMap B' S b) := by
      rw [IsScalarTower.algebraMap_apply B' S' S, ← hb, map_mul]
      exact hx.mul (h7.map _)
    have h9 : IsUnit (algebraMap B' S' b) :=
      IsLocalization.map_units S' (⟨b, fun hu ↦ hu h8⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left (hb ▸ h9)⟩
  have h8 (a : A') : algebraMap S' S (algebraMap A' S' a) = algebraMap A S (algebraMap A' A a) := by
      rw [IsScalarTower.algebraMap_apply S' C' S, ← IsScalarTower.algebraMap_apply A' S' C',
        IsScalarTower.algebraMap_apply A' A C', ← IsScalarTower.algebraMap_apply A C' S]
  have h6 : IsLocalHom (algebraMap A' S') := by
    constructor
    intro a ha
    have h7 := ha.map (algebraMap S' S)
    rw [h8] at h7
    exact isUnit_of_map_unit _ _ (isUnit_of_map_unit _ _ h7)
  have e : algebraMap C S (algebraMap B' C b) = algebraMap S' S (algebraMap B' S' b) := by
    rw [← IsScalarTower.algebraMap_apply B' C S, ← IsScalarTower.algebraMap_apply B' S' S]
  rw [e] at h ⊢
  have h10 : ((maximalIdeal A').map (algebraMap A' S')).map (algebraMap S' S) ≤
      (maximalIdeal A).map (algebraMap A S) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, h8]
    exact Ideal.mem_map_of_mem _ fun hu ↦ ha (isUnit_of_map_unit _ _ hu)
  have h9 := noetherian (A := A') (algebraMap B' S' b) fun y hy ↦
    descent (A := A) (C := C') (S := S) y (h _ (by
      rw [← map_mul]
      exact h10 (Ideal.mem_map_of_mem _ hy)))
  have := h9.2
  exact ascent (A' := A') (C := C') h9.1

/-- Every element of `A ⊗ B` comes from `A₀ ⊗ B` for a finitely generated subalgebra `A₀`. -/
theorem exists_fg_map_eq {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (z : A ⊗[R] B) : ∃ (A₀ : Subalgebra R A) (_ : A₀.FG) (w : A₀ ⊗[R] B),
      Algebra.TensorProduct.map A₀.val (.id R B) w = z := by
  have mono {A₁ A₂ : Subalgebra R A} (h : A₁ ≤ A₂) (w : A₁ ⊗[R] B) :
      ∃ w' : A₂ ⊗[R] B, Algebra.TensorProduct.map A₂.val (.id R B) w' =
        Algebra.TensorProduct.map A₁.val (.id R B) w := by
    refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion h) (.id R B) w, ?_⟩
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  induction z with
  | tmul a b =>
    exact ⟨Algebra.adjoin R {a}, ⟨{a}, by simp⟩, ⟨a, Algebra.subset_adjoin rfl⟩ ⊗ₜ b,
      Algebra.TensorProduct.map_tmul ..⟩
  | add x y hx hy =>
    obtain ⟨A₁, h₁, w₁, rfl⟩ := hx
    obtain ⟨A₂, h₂, w₂, rfl⟩ := hy
    obtain ⟨w₁', e₁⟩ := mono (le_sup_left : A₁ ≤ A₁ ⊔ A₂) w₁
    obtain ⟨w₂', e₂⟩ := mono (le_sup_right : A₂ ≤ A₁ ⊔ A₂) w₂
    exact ⟨A₁ ⊔ A₂, h₁.sup h₂, w₁' + w₂', by rw [map_add, e₁, e₂]⟩

/-- **The fibrewise criterion for relative effective Cartier divisors** (The Stacks Project,
Tag 062Y), in the local form that is needed here. Let `B` be a flat algebra of finite type over a
Noetherian ring `R`, let `A` be a local `R`-algebra, not necessarily Noetherian, and `S` a local
ring that is flat over `C = A ⊗_R B`, with `A → S` local. If an element of `C` is a non-zero-divisor
on `S ⧸ m_A S`, then it is one on `S`, and the quotient of `S` by it is flat over `A`. -/
theorem fibrewise {R A B C S : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra A C]
    [Algebra B C] [IsScalarTower R A C] [IsScalarTower R B C] [Algebra A S] [Algebra C S]
    [IsScalarTower A C S] [Algebra.IsPushout R A B C] [Module.Flat C S] [Algebra.FiniteType R B]
    [Module.Flat R B] [IsLocalRing A] [IsLocalRing S] [IsLocalHom (algebraMap A S)] (c : C)
    (h : ∀ y : S, algebraMap C S c * y ∈
      (maximalIdeal A).map (algebraMap A S) → y ∈ (maximalIdeal A).map (algebraMap A S)) :
    IsSMulRegular S (algebraMap C S c) ∧
      Module.Flat A (S ⧸ Ideal.span {algebraMap C S c}) := by
  -- `c` comes from `A₀ ⊗ B` for a subalgebra `A₀` of `A` of finite type
  let e := Algebra.IsPushout.equiv R A B C
  obtain ⟨A₀, hA₀, w, hw⟩ := exists_fg_map_eq (e.symm c)
  have hA₀ : Algebra.FiniteType R A₀ := (Subalgebra.fg_iff_finiteType _).mp hA₀
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R A₀
  let P := (maximalIdeal A).comap (algebraMap A₀ A)
  let A' := Localization.AtPrime P
  let f : A' →ₐ[R] A := IsLocalization.liftAlgHom (M := P.primeCompl) (f := A₀.val)
    fun y ↦ by_contra fun hu ↦ y.2 hu
  let : Algebra A' A := f.toRingHom.toAlgebra
  have hf (x : A₀) : algebraMap A' A (algebraMap A₀ A' x) = x :=
    IsLocalization.lift_eq (M := P.primeCompl) _ x
  have a1 : IsScalarTower R A' A := .of_algHom f
  have a2 : IsLocalHom (algebraMap A' A) := ⟨fun x hx ↦ by
    obtain ⟨⟨b, c⟩, hb⟩ := IsLocalization.surj P.primeCompl x
    have h7 : IsUnit (algebraMap A₀ A' c) := IsLocalization.map_units A' c
    have h8 : IsUnit (algebraMap A₀ A b) := by
      change IsUnit (b : A)
      rw [← hf, ← hb, map_mul]
      exact hx.mul (h7.map _)
    have h9 : IsUnit (algebraMap A₀ A' b) :=
      IsLocalization.map_units A' (⟨b, fun hu ↦ hu h8⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left (hb ▸ h9)⟩
  let B' := A' ⊗[R] B
  let : Algebra A' C := ((algebraMap A C).comp (algebraMap A' A)).toAlgebra
  have a3 : IsScalarTower A' A C := .of_algebraMap_eq fun _ ↦ rfl
  have a4 : IsScalarTower R A' C := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A C, IsScalarTower.algebraMap_apply R A' A]
    rfl
  let g : B' →ₐ[A'] C := Algebra.TensorProduct.lift (Algebra.ofId A' C)
    (IsScalarTower.toAlgHom R B C) fun _ _ ↦ .all _ _
  let : Algebra B' C := g.toRingHom.toAlgebra
  have hg (a : A') (b : B) : algebraMap B' C (a ⊗ₜ b) = algebraMap A' C a * algebraMap B C b :=
    Algebra.TensorProduct.lift_tmul ..
  have a5 : IsScalarTower A' B' C := .of_algHom g
  have a6 : IsScalarTower B B' C := .of_algebraMap_eq fun x ↦ by
    refine Eq.trans ?_ (hg 1 x).symm
    rw [map_one, one_mul]
  have a7 : IsScalarTower R B' C := .of_algHom (g.restrictScalars R)
  have a8 : Algebra.IsPushout A' A B' C :=
    (Algebra.IsPushout.comp_iff R A' B B').mp ‹Algebra.IsPushout R A B C›
  have a9 : IsNoetherianRing A' := IsLocalization.isNoetherianRing P.primeCompl _ ‹_›
  have a10 : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing A' B'
  have a11 : Module.Flat A' B' := inferInstance
  -- the image of `w`
  let b : B' := Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A₀ A') (.id R B) w
  have hb : algebraMap B' C b = c := by
    have h1 (w : A₀ ⊗[R] B) :
        algebraMap B' C (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R A₀ A') (.id R B) w) =
          e (Algebra.TensorProduct.map A₀.val (.id R B) w) := by
      induction w with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.IsPushout.equiv_tmul]
        refine (hg _ _).trans ?_
        rw [IsScalarTower.algebraMap_apply A' A C]
        exact congrArg (fun z ↦ algebraMap A C z * algebraMap B C y) (hf x)
    rw [h1, hw, e.apply_symm_apply]
  rw [← hb] at h ⊢
  exact of_noetherian_model (A' := A') (B' := B') b h

/-- Let the closed fibre `S ⧸ m_A S` be reduced and `S ⧸ s` quasi-finite over `A`. Then `s` is a
non-zero-divisor on the closed fibre, unless the closed fibre is itself quasi-finite. -/
theorem regular_or_quasiFinite {A S : Type u} [CommRing A] [IsLocalRing A] [CommRing S]
    [IsLocalRing S] [Algebra A S] (s : S)
    (hJ : ((maximalIdeal A).map (algebraMap A S)).IsRadical)
    [Algebra.QuasiFinite A (S ⧸ Ideal.span {s})] :
    (∀ y : S, s * y ∈ (maximalIdeal A).map (algebraMap A S) →
      y ∈ (maximalIdeal A).map (algebraMap A S)) ∨
    Algebra.QuasiFinite A (S ⧸ (maximalIdeal A).map (algebraMap A S)) := by
  set J := (maximalIdeal A).map (algebraMap A S)
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  push Not at h
  obtain ⟨y, hy, hyJ⟩ := h
  have hr (x : S) (hx : ∀ Q : Ideal S, Q.IsPrime → J ≤ Q → x ∈ Q) : x ∈ J := by
    rw [← hJ.radical, Ideal.radical_eq_sInf, Submodule.mem_sInf]
    exact fun Q hQ ↦ hx Q hQ.2 hQ.1
  obtain ⟨Q, hQ, hJQ, hyQ⟩ : ∃ Q : Ideal S, Q.IsPrime ∧ J ≤ Q ∧ y ∉ Q := by
    by_contra! hcon
    exact hyJ (hr y hcon)
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hJQ
  have hPp : P.IsPrime := hP.1.1
  have hsP : s ∈ P := (hPp.mem_or_mem (hP.1.2 hy)).resolve_right fun h ↦ hyQ (hPQ h)
  have hle : Ideal.span {s} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hsP
  have h1 : Algebra.QuasiFinite A (S ⧸ P) :=
    .of_surjective_algHom (Ideal.Quotient.factorₐ A hle) (Ideal.Quotient.factor_surjective hle)
  let f : ResidueField A →+* S ⧸ P := Ideal.Quotient.lift _ (algebraMap A (S ⧸ P)) fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1.2 (Ideal.mem_map_of_mem _ ha))
  let : Algebra (ResidueField A) (S ⧸ P) := f.toAlgebra
  have : IsScalarTower A (ResidueField A) (S ⧸ P) := .of_algebraMap_eq fun _ ↦ rfl
  have h2 : Algebra.QuasiFinite (ResidueField A) (S ⧸ P) := .of_restrictScalars A _ _
  have h3 : Module.Finite (ResidueField A) (S ⧸ P) := .of_quasiFinite
  have h4 : IsField (S ⧸ P) := isField_of_isIntegral_of_isField' (Field.toIsField (ResidueField A))
  have h5 : P = maximalIdeal S := eq_maximalIdeal (Ideal.Quotient.maximal_of_isField _ h4)
  have h6 : J = P := le_antisymm hP.1.2 fun x hx ↦ hr x fun Q hQ hJQ ↦
    hP.2 ⟨hQ, hJQ⟩ (h5 ▸ le_maximalIdeal hQ.ne_top) hx
  rw [h6]
  exact h1

/-- Radical ideals stay radical in a localization. -/
theorem isRadical_map {C S : Type u} [CommRing C] [CommRing S] [Algebra C S] (M : Submonoid C)
    [IsLocalization M S] {I : Ideal C} (hI : I.IsRadical) : (I.map (algebraMap C S)).IsRadical := by
  rintro z ⟨n, hn⟩
  obtain ⟨c, m, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_mem_map_algebraMap_iff] at hn
  obtain ⟨u, hu, hn⟩ := hn
  rw [IsLocalization.mk'_mem_map_algebraMap_iff]
  refine ⟨u, hu, hI ⟨n + 1, ?_⟩⟩
  convert I.mul_mem_left (u ^ n * c) hn using 1
  ring

/-- **The fibrewise criterion on a reduced fibre.** Let `B` be a flat algebra of finite type over a
Noetherian ring `R`, `A₀` an `R`-algebra and `A`, `S` local rings of `A₀` and of `A₀ ⊗_R B`, with
`A → S` local. Suppose that `B` has a reduced fibre over the residue field of `A`, and that `S ⧸ s`
is quasi-finite over `A`. Then `s` is a non-zero-divisor and `S ⧸ s` is flat over `A`, unless the
closed fibre of `S` is quasi-finite. -/
theorem fibrewise_or_quasiFinite {R A₀ B C₀ A S : Type u} [CommRing R] [IsNoetherianRing R]
    [CommRing A₀] [CommRing B] [CommRing C₀] [CommRing A] [CommRing S] [Algebra R A₀] [Algebra R B]
    [Algebra R C₀] [Algebra A₀ C₀] [Algebra B C₀] [IsScalarTower R A₀ C₀] [IsScalarTower R B C₀]
    [Algebra.IsPushout R A₀ B C₀] [Algebra.FiniteType R B] [Module.Flat R B] [Algebra A₀ A]
    [Algebra R A] [IsScalarTower R A₀ A] (M : Submonoid A₀) [IsLocalization M A] [Algebra C₀ S]
    (N : Submonoid C₀) [IsLocalization N S] [Algebra A S] [Algebra A₀ S] [IsScalarTower A₀ A S]
    [IsScalarTower A₀ C₀ S] [IsLocalRing A] [IsLocalRing S] [IsLocalHom (algebraMap A S)]
    (hred : IsReduced (ResidueField A ⊗[R] B)) (s : S)
    [Algebra.QuasiFinite A (S ⧸ Ideal.span {s})] :
    (IsSMulRegular S s ∧ Module.Flat A (S ⧸ Ideal.span {s})) ∨
      Algebra.QuasiFinite A (S ⧸ (maximalIdeal A).map (algebraMap A S)) := by
  let C := A ⊗[A₀] C₀
  let f : C →ₐ[A] S := Algebra.TensorProduct.lift (Algebra.ofId A S)
    (IsScalarTower.toAlgHom A₀ C₀ S) fun _ _ ↦ .all _ _
  let : Algebra C S := f.toRingHom.toAlgebra
  have a1 : IsScalarTower A C S := .of_algHom f
  have a2 : IsScalarTower C₀ C S := .of_algebraMap_eq fun x ↦ by
    refine Eq.trans ?_ (Algebra.TensorProduct.lift_tmul ..).symm
    rw [map_one, one_mul]
    rfl
  let : Algebra B C := ((algebraMap C₀ C).comp (algebraMap B C₀)).toAlgebra
  have a0 : IsScalarTower B C₀ C := .of_algebraMap_eq fun _ ↦ rfl
  have a3 : IsScalarTower R B C := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply B C₀ C, ← IsScalarTower.algebraMap_apply R B C₀,
      IsScalarTower.algebraMap_apply R A₀ C₀, ← IsScalarTower.algebraMap_apply A₀ C₀ C,
      IsScalarTower.algebraMap_apply A₀ A C, ← IsScalarTower.algebraMap_apply R A₀ A]
    rfl
  have a3' : IsScalarTower R C₀ C := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A₀ C₀, ← IsScalarTower.algebraMap_apply A₀ C₀ C,
      IsScalarTower.algebraMap_apply A₀ A C, ← IsScalarTower.algebraMap_apply R A₀ A]
    rfl
  have a4 : Algebra.IsPushout R A B C :=
    (Algebra.IsPushout.comp_iff R A₀ B C₀).mpr inferInstance
  let M' := Algebra.algebraMapSubmonoid C₀ M
  have a5 : Module.Flat C S := (Module.flat_iff_of_isLocalization C M' S).mpr
    (IsLocalization.flat S N)
  -- the closed fibre of `S` is reduced
  let N' : Submonoid C₀ := (IsUnit.submonoid S).comap (algebraMap C₀ S)
  have b1 : IsLocalization N' S :=
    IsLocalization.of_le N N' (fun x hx ↦ IsLocalization.map_units S ⟨x, hx⟩) fun x hx ↦ hx
  have b2 : M' ≤ N' := by
    rintro _ ⟨x, hx, rfl⟩
    change IsUnit _
    rw [← IsScalarTower.algebraMap_apply A₀ C₀ S, IsScalarTower.algebraMap_apply A₀ A S]
    exact (IsLocalization.map_units A ⟨x, hx⟩).map _
  have b3 := IsLocalization.isLocalization_of_submonoid_le C S M' N' b2
  let κ := ResidueField A
  let D := κ ⊗[A] C
  let : Algebra B D := ((algebraMap C D).comp (algebraMap B C)).toAlgebra
  have c0 : IsScalarTower B C D := .of_algebraMap_eq fun _ ↦ rfl
  have c1 : IsScalarTower R B D := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply B C D, ← IsScalarTower.algebraMap_apply R B C,
      IsScalarTower.algebraMap_apply R A C, ← IsScalarTower.algebraMap_apply A C D,
      ← IsScalarTower.algebraMap_apply R A D]
  have c1' : IsScalarTower R C D := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply R A C, ← IsScalarTower.algebraMap_apply A C D,
      ← IsScalarTower.algebraMap_apply R A D]
  have c2 : Algebra.IsPushout R κ B D := (Algebra.IsPushout.comp_iff R A B C).mpr inferInstance
  have c3 : IsReduced D :=
    isReduced_of_injective (Algebra.IsPushout.equiv R κ B D).symm
      (Algebra.IsPushout.equiv R κ B D).symm.injective
  have c4 : ((maximalIdeal A).map (algebraMap A C)).IsRadical := by
    rintro x ⟨n, hn⟩
    have h1 : algebraMap C D (x ^ n) = 0 := (one_tmul_eq_zero_iff (maximalIdeal A) _).mpr hn
    refine (one_tmul_eq_zero_iff (maximalIdeal A) x).mp ?_
    rw [map_pow] at h1
    exact (show IsReduced D from c3).eq_zero _ ⟨n, h1⟩
  have c5 : ((maximalIdeal A).map (algebraMap A S)).IsRadical := by
    rw [IsScalarTower.algebraMap_eq A C S, ← Ideal.map_map]
    exact isRadical_map (N'.map (algebraMap C₀ C)) c4
  refine (regular_or_quasiFinite s c5).imp_left fun h ↦ ?_
  -- up to a unit, `s` comes from `C`
  obtain ⟨⟨c, n⟩, hc⟩ := IsLocalization.surj N s
  have hn : IsUnit (algebraMap C₀ S n) := IsLocalization.map_units S n
  have hc' : algebraMap C S (algebraMap C₀ C c) = algebraMap C₀ S n * s := by
    rw [← IsScalarTower.algebraMap_apply C₀ C S, mul_comm]
    exact hc.symm
  have h1 := fibrewise (R := R) (A := A) (B := B) (S := S) (algebraMap C₀ C c) fun y hy ↦ by
    rw [hc', mul_assoc] at hy
    exact h y ((Ideal.unit_mul_mem_iff_mem _ hn).mp hy)
  rw [hc', Ideal.span_singleton_mul_left_unit hn] at h1
  exact ⟨IsSMulRegular.of_mul h1.1, h1.2⟩
/-- If the closed fibre of a local ring `S` of an `A₀`-algebra of finite type is quasi-finite over
the local ring `A` of `A₀`, then so is `S`, by Zariski's main theorem. -/
theorem quasiFinite_of_closedFibre {A₀ C₀ A S : Type u} [CommRing A₀] [CommRing C₀] [CommRing A]
    [CommRing S] [Algebra A₀ C₀] [Algebra.FiniteType A₀ C₀] [Algebra A₀ A] [Algebra C₀ S]
    [Algebra A S] [Algebra A₀ S] [IsScalarTower A₀ A S] [IsScalarTower A₀ C₀ S]
    (p : Ideal A₀) [p.IsPrime] [IsLocalization.AtPrime A p] (q : Ideal C₀) [q.IsPrime]
    [IsLocalization.AtPrime S q] [IsLocalRing A] [IsLocalRing S] [IsLocalHom (algebraMap A S)]
    [h : Algebra.QuasiFinite A (S ⧸ (maximalIdeal A).map (algebraMap A S))] :
    Algebra.QuasiFinite A S := by
  have hp : (maximalIdeal A).comap (algebraMap A₀ A) = p :=
    IsLocalization.AtPrime.under_maximalIdeal A p
  have hq : (maximalIdeal S).comap (algebraMap C₀ S) = q :=
    IsLocalization.AtPrime.under_maximalIdeal S q
  have hl : (maximalIdeal S).comap (algebraMap A S) = maximalIdeal A :=
    ((IsLocalRing.local_hom_TFAE (algebraMap A S)).out 1 5 rfl rfl).mp ‹_›
  have hpq : q.under A₀ = p := by
    rw [← hp, ← hq, Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A₀ A S, ← Ideal.comap_comap, hl]
  have hA : Algebra.QuasiFinite A₀ A := .of_isLocalization p.primeCompl
  have hJ : (maximalIdeal A).map (algebraMap A S) = (q.under A₀).map (algebraMap A₀ S) := by
    rw [hpq, IsScalarTower.algebraMap_eq A₀ A S, ← Ideal.map_map,
      IsLocalization.AtPrime.map_eq_maximalIdeal p A]
  let S₁ := Localization.AtPrime q
  let e : S ≃ₐ[C₀] S₁ := IsLocalization.algEquiv q.primeCompl S S₁
  have h1 : Algebra.QuasiFinite A₀ (S ⧸ (maximalIdeal A).map (algebraMap A S)) :=
    .trans A₀ A _
  have h2 : Algebra.QuasiFinite A₀ (S₁ ⧸ (q.under A₀).map (algebraMap A₀ S₁)) := by
    have hle : (maximalIdeal A).map (algebraMap A S) ≤
        ((q.under A₀).map (algebraMap A₀ S₁)).comap (e.restrictScalars A₀ : S →ₐ[A₀] S₁) := by
      rw [hJ, Ideal.map_le_iff_le_comap]
      intro x hx
      change e (algebraMap A₀ S x) ∈ (q.under A₀).map (algebraMap A₀ S₁)
      rw [show e (algebraMap A₀ S x) = algebraMap A₀ S₁ x from (e.restrictScalars A₀).commutes x]
      exact Ideal.mem_map_of_mem _ hx
    refine .of_surjective_algHom (Ideal.quotientMapₐ _ (e.restrictScalars A₀ : S →ₐ[A₀] S₁) hle) ?_
    exact Ideal.quotientMap_surjective (H := hle) e.surjective
  have h3 : Algebra.WeaklyQuasiFiniteAt A₀ q := (Algebra.weaklyQuasiFiniteAt_iff ..).mpr h2
  have h4 : Algebra.QuasiFinite A₀ S₁ := Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q
  have h5 : Algebra.QuasiFinite A₀ S :=
    (Algebra.QuasiFinite.iff_of_algEquiv (e.restrictScalars A₀)).mpr h4
  exact .of_restrictScalars A₀ A S
end SectionConjecture.Standard.FibrewiseCartier
