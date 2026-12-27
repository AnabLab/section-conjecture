import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.RingHom.Etale
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import SectionConjecture.LogBound.InverseChart.Tangent

/-!
# Étale coordinates from a basis of the cotangent space

Trperiod 779–795. Functions on a smooth affine scheme whose linear parts
at a rational point form a basis of the cotangent space are étale
coordinates on a principal neighbourhood of the point. The functions
need not vanish at the point, so both the raw and the centred parameters
are covered.

* `bijective_evalPi`: tangent vectors at the point of the local ring are
  determined by arbitrary values on the coordinates.
* `exists_formalChart`: the principal neighbourhood.
* `formalChart_tensor`: the product of two charts.
* `etale_aeval`: over a finitely presented algebra, a formal chart is an
  étale map from the polynomial ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Module RingHom

variable {k R ι : Type} [Field k] [CommRing R] [Algebra k R] (q : R →ₐ[k] k)

local instance : (aug q).IsPrime := RingHom.ker_isPrime q

/-- Evaluation at the origin on the local ring there. -/
def atLocal : Localization.AtPrime (aug q) →+* k :=
  IsLocalization.lift (M := (aug q).primeCompl) (g := q.toRingHom)
    fun y => isUnit_iff_ne_zero.mpr y.property

@[simp] theorem atLocal_algebraMap (r : R) :
    atLocal q (algebraMap R (Localization.AtPrime (aug q)) r) = q r :=
  IsLocalization.lift_eq _ r

instance : IsLocalHom (atLocal q) := by
  refine ⟨fun a ha => ?_⟩
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (aug q).primeCompl a
  refine (IsLocalization.AtPrime.isUnit_mk'_iff _ (aug q) r s).mpr fun hr => ?_
  apply ha.ne_zero
  rw [atLocal, IsLocalization.lift_mk']
  rw [show q.toRingHom r = 0 from hr, zero_mul]

/-- A linear form on the cotangent space, as a tangent vector. -/
def tangent (φ : (aug q).Cotangent →ₗ[k] k) : (algebraMap k R).Tangent q.toRingHom :=
  Tangent.mk (fun r => φ (linear q r)) (fun a b => by simp)
    (fun a b => by rw [linear_mul]; simp) (fun r => by simp)

/-- A tangent vector vanishes when it vanishes on functions spanning the cotangent space. -/
theorem tangent_eq_zero {z : ι → R} (e : Basis ι k (aug q).Cotangent)
    (he : ∀ i, e i = linear q (z i)) (v : (algebraMap k R).Tangent q.toRingHom)
    (hv : ∀ i, v (z i) = 0) (r : R) : v r = 0 := by
  have hs (c : k) (a : R) : v (c • a) = c * v a := by
    rw [Algebra.smul_def, Tangent.leibniz, Tangent.base, mul_zero, add_zero]
    congr 1
    exact q.commutes c
  let V : R →ₗ[k] k := { toFun := v, map_add' := map_add v, map_smul' := hs }
  have hsq : ∀ a ∈ aug q ^ 2, V a = 0 := by
    intro a ha
    rw [pow_two] at ha
    refine Submodule.mul_induction_on ha (fun m hm n hn => ?_) fun x y hx hy => ?_
    · change v (m * n) = 0
      rw [Tangent.leibniz, show q.toRingHom m = 0 from hm, show q.toRingHom n = 0 from hn,
        zero_mul, zero_mul, add_zero]
    · rw [map_add, hx, hy, add_zero]
  have hk (a : R) (ha : linear q a = 0) : V a = 0 := by
    have h := hsq _ (((aug q).toCotangent_eq_zero (diff q a)).mp ha)
    rw [diff_val, map_sub] at h
    rw [sub_eq_zero.mp h]
    exact v.base (q a)
  obtain ⟨s, hs⟩ := (linear q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (linear_surjective q))
  have hφ : (V ∘ₗ s) ∘ₗ linear q = V := LinearMap.ext fun a => by
    rw [← sub_eq_zero]
    change V (s (linear q a)) - V a = 0
    rw [← map_sub]
    exact hk _ (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs (linear q a))
  have h0 : V ∘ₗ s = 0 := e.ext fun i => by
    rw [he]
    exact (LinearMap.congr_fun hφ (z i)).trans (hv i)
  rw [h0] at hφ
  exact (LinearMap.congr_fun hφ r).symm

variable {q}

/-- Tangent vectors of the local ring at the origin have unique prescribed
values on a family whose linear parts are a basis. -/
theorem bijective_evalPi {z : ι → R} (e : Basis ι k (aug q).Cotangent)
    (he : ∀ i, e i = linear q (z i)) :
    Function.Bijective (Tangent.evalPi (algebraMap k (Localization.AtPrime (aug q)))
      (atLocal q) (algebraMap R (Localization.AtPrime (aug q)) ∘ z)) := by
  let A := Localization.AtPrime (aug q)
  let g : R →+* A := algebraMap R A
  have hc : (atLocal q).comp g = q.toRingHom := RingHom.ext (atLocal_algebraMap q)
  have hf : (algebraMap k A) = g.comp (algebraMap k R) := IsScalarTower.algebraMap_eq k R A
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    let w : (algebraMap k R).Tangent q.toRingHom :=
      Tangent.push (RingHom.id k) g (by rw [RingHom.comp_id, hf]) hc v
    have hw : ∀ r, v (g r) = 0 := tangent_eq_zero q e he w fun i => congrFun hv i
    have hu : g.UnramCoord (Empty.elim : Empty → A) :=
      (FormallyEtale.localization (aug q).primeCompl).formallyUnramified.unramCoord _
    let v' : g.Tangent (atLocal q) := Tangent.mk v (map_add v) v.leibniz hw
    have h0 : v' = 0 := hu.ext_tangent (fun i => i.elim)
    exact Tangent.ext fun a => congrArg (fun t : g.Tangent (atLocal q) => t a) h0
  · intro w
    let t := tangent q (e.constr k w)
    have ht (i : ι) : t (z i) = w i := by
      change e.constr k w (linear q (z i)) = w i
      rw [← he, e.constr_basis]
    let D : A →+* DualNumber k := IsLocalization.lift (M := (aug q).primeCompl)
      (g := t.dualHom) fun y => by
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
        exact isUnit_iff_ne_zero.mpr y.property
    have hD (r : R) : D (g r) = t.dualHom r := IsLocalization.lift_eq _ r
    obtain ⟨v, hv⟩ := Tangent.exists_dualHom (f := algebraMap k A) (x := atLocal q) D
      (IsLocalization.ringHom_ext (aug q).primeCompl (RingHom.ext fun r => by
        change DualNumber.red k (D (g r)) = atLocal q (g r)
        rw [hD, atLocal_algebraMap]
        rfl))
      (RingHom.ext fun c => by
        change D (algebraMap k A c) = algebraMap k _ (atLocal q (algebraMap k A c))
        rw [hf, RingHom.comp_apply, hD, atLocal_algebraMap]
        exact RingHom.congr_fun t.dualHom_comp c)
    refine ⟨v, funext fun i => ?_⟩
    rw [← ht i]
    change v (g (z i)) = t (z i)
    rw [← Tangent.snd_dualHom v, hv, hD]
    rfl

/-- **Étale coordinates at a rational point.** Functions with independent
linear parts spanning the cotangent space are étale coordinates on a
principal neighbourhood. -/
theorem exists_formalChart [Algebra.Smooth k R] {z : ι → R}
    (e : Basis ι k (aug q).Cotangent) (he : ∀ i, e i = linear q (z i)) :
    ∃ f : R, q f ≠ 0 ∧
      (algebraMap k (Localization.Away f)).FormalChart
        (algebraMap R (Localization.Away f) ∘ z) := by
  let A := Localization.AtPrime (aug q)
  have hs : Algebra.FormallySmooth k A :=
    have : Algebra.FormallyEtale R A := .of_isLocalization (aug q).primeCompl
    .comp k R A
  have ht : Algebra.EssFiniteType k A := inferInstance
  have hc : (algebraMap k A).FormalChart (algebraMap R A ∘ z) :=
    (formalChart_iff_bijective_evalPi (formallySmooth_algebraMap.mpr hs)
      (essFiniteType_algebraMap.mpr ht) (atLocal q)).mpr (bijective_evalPi e he)
  have : Finite ι := hc.formalCoord.finite (essFiniteType_algebraMap.mpr ht)
  let B := MvPolynomial ι k
  let F : B →ₐ[k] R := MvPolynomial.aeval z
  let := F.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq' F.comp_algebraMap.symm
  have : Algebra.FinitePresentation B R := .of_restrict_scalars_finitePresentation k B R
  have : Algebra.IsEtaleAt B (aug q) := by
    apply formallyEtale_algebraMap.mp
    rw [IsScalarTower.algebraMap_eq B R A]
    unfold FormalChart at hc
    rw [IsScalarTower.algebraMap_eq k R A] at hc
    rwa [show algebraMap B R = MvPolynomial.eval₂Hom (algebraMap k R) z from rfl,
      MvPolynomial.comp_eval₂Hom]
  obtain ⟨f, hf, hE⟩ := Algebra.exists_etale_of_isEtaleAt (R := B) (aug q)
  refine ⟨f, hf, ?_⟩
  have h := formallyEtale_algebraMap.mpr hE.formallyEtale
  rw [IsScalarTower.algebraMap_eq B R (Localization.Away f),
    show algebraMap B R = MvPolynomial.eval₂Hom (algebraMap k R) z from rfl,
    MvPolynomial.comp_eval₂Hom, ← IsScalarTower.algebraMap_eq] at h
  exact h

/-- A finite formal chart of a finitely presented algebra is an étale map
from the polynomial ring. -/
theorem etale_aeval [Finite ι] [Algebra.FinitePresentation k R] {z : ι → R}
    (h : (algebraMap k R).FormalChart z) :
    (MvPolynomial.aeval (R := k) z).toRingHom.Etale := by
  let B := MvPolynomial ι k
  let F : B →ₐ[k] R := MvPolynomial.aeval z
  let := F.toRingHom.toAlgebra
  have : IsScalarTower k B R := .of_algebraMap_eq' F.comp_algebraMap.symm
  exact ⟨h, .of_restrict_scalars_finitePresentation k B R⟩

section Product

open scoped TensorProduct
open Algebra.TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Two formal charts vary independently on the product. -/
theorem formalChart_tensor {B B' ι' : Type} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {z : ι → B} {z' : ι' → B'} (h : (algebraMap k B).FormalChart z)
    (h' : (algebraMap k B').FormalChart z') :
    (algebraMap k (B ⊗[k] B')).FormalChart
      (Sum.elim ((includeLeft : B →ₐ[k] B ⊗[k] B') ∘ z)
        ((includeRight : B' →ₐ[k] B ⊗[k] B') ∘ z')) := by
  have := h.comp (h'.baseChange (S := B) (B := B ⊗[k] B') inferInstance)
  rwa [← IsScalarTower.algebraMap_eq] at this

end Product

end
end SectionConjecture.LogBound.InverseChart
