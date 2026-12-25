import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Flat base change of an intersection of ideals

A flat ring map `φ : A → B` carries `I ∩ J` to `IB ∩ JB` (`map_inf_of_flat`). So the pullback of
ideal sheaves along a flat morphism of schemes commutes with intersections
(`comap_inf_of_flat`): the scheme-theoretic union of two closed subschemes is compatible with flat
base change.
-/

open CategoryTheory AlgebraicGeometry TensorProduct

namespace SectionConjecture.Standard

universe u

/-- **Standard result.** A flat ring map `φ : A → B` commutes with intersections of ideals:
`(I ∩ J) B = I B ∩ J B`.

Stacks Project, Lemma 10.39.2 (Tag 0BBY), for the module `B`: `I B ∩ J B = (I ∩ J) B` for a flat
`A`-module `B`. Searched Mathlib, TauCeti and openai/math: Mathlib has only `Ideal.map_inf_le`, and
openai/math has the case of a field extension (`submodule_baseChange_inf`). The proof tensors the
injection `A/(I ∩ J) → A/I × A/J` with `B`. -/
theorem map_inf_of_flat {A B : Type*} [CommRing A] [CommRing B] {φ : A →+* B} (hφ : φ.Flat)
    (I J : Ideal A) : (I ⊓ J).map φ = I.map φ ⊓ J.map φ := by
  algebraize [φ]
  refine le_antisymm (Ideal.map_inf_le φ) fun b hb => ?_
  -- `b ⊗ 1` in `B ⊗[A] (A ⧸ K)` vanishes exactly when `b ∈ K B`.
  have key (K : Ideal A) : b ⊗ₜ[A] (1 : A ⧸ K) = 0 ↔ b ∈ K.map φ := by
    rw [← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B K, map_eq_zero_iff _
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B K).injective,
      Ideal.Quotient.eq_zero_iff_mem]
    rfl
  let f : A ⧸ (I ⊓ J) →ₗ[A] (A ⧸ I) × (A ⧸ J) :=
    LinearMap.prod (Submodule.factor inf_le_left) (Submodule.factor inf_le_right)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h1 : (Submodule.Quotient.mk a : A ⧸ I) = 0 := congrArg Prod.fst hx
    have h2 : (Submodule.Quotient.mk a : A ⧸ J) = 0 := congrArg Prod.snd hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨(Submodule.Quotient.mk_eq_zero _).mp h1, (Submodule.Quotient.mk_eq_zero _).mp h2⟩
  have h0 : f.lTensor B (b ⊗ₜ[A] 1) = 0 := by
    apply (TensorProduct.prodRight A A B (A ⧸ I) (A ⧸ J)).injective
    rw [LinearMap.lTensor_tmul, TensorProduct.prodRight_tmul, map_zero]
    exact Prod.ext ((key I).mpr hb.1) ((key J).mpr hb.2)
  exact (key _).mp (Module.Flat.lTensor_preserves_injective_linearMap f hf
    (h0.trans (map_zero _).symm))

/-- **Standard result.** The pullback of ideal sheaves along a flat morphism commutes with
intersections: `f⁻¹(I ∩ J) = f⁻¹ I ∩ f⁻¹ J`. So the scheme-theoretic union of two closed
subschemes commutes with flat base change.

Stacks Project, Lemma 10.39.2 (Tag 0BBY) on stalks, with Lemma 26.17.6 (Tag 01JU) for the ideal
of a base change of a closed immersion. Searched Mathlib, TauCeti and openai/math: nothing found.
The proof compares stalks (`Scheme.IdealSheafData.stalk_comap`) and uses `map_inf_of_flat`. -/
theorem comap_inf_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (I J : Y.IdealSheafData) :
    (I ⊓ J).comap f = I.comap f ⊓ J.comap f :=
  Scheme.IdealSheafData.ext_stalk fun x => by
    simp only [Scheme.IdealSheafData.stalk_comap, Scheme.IdealSheafData.stalk_inf]
    exact map_inf_of_flat (Flat.stalkMap f x) _ _

end SectionConjecture.Standard
