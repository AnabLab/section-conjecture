import SectionConjecture.Standard.ComplexTateForm
import OAI.NumberTheory.Transcendence.Proofs.ExponentialIndependence
import OAI.NumberTheory.RankCircuits.EC.Extend
import OAI.NumberTheory.Transcendence.Arith.Local.Action
import OAI.NumberTheory.ShaAV.Statement.AbVar
import TauCeti.Algebra.Module.Torsion.TateModule
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# Transport of a Tate pairing to the completed algebraic closure of ℚₚ

We use a field isomorphism to transport the pairing from the complex points, including
the action on the roots of unity. Only the field structure enters here. This supplies
the polarization used in the lower bound for the multiplicative part in §4.
-/

open TauCeti
open scoped OAI.NumberTheory.RankCircuits

set_option autoImplicit false

namespace SectionConjecture.Standard

/-- The completed algebraic closure of `ℚ_p` and `ℂ` are isomorphic as fields. -/
theorem nonempty_padicComplexRingEquiv (p : ℕ) [Fact p.Prime] : Nonempty (ℂ_[p] ≃+* ℂ) := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  obtain ⟨e, _⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_Cp
    (p := q) (algebraMap ℚ ℂ) (algebraMap ℚ (OAI.NumberTheory.RankCircuits.Cp q))
  exact ⟨e.symm⟩

/-- A right-nondegenerate form on the Tate module with the cyclotomic transformation law. -/
def HasTateForm {k : Type} [Field k] (A : SAV.AbVar k) (Ω : Type) [Field Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ e : LinearMap.BilinForm ℤ_[p] (TateModule p (A.Point Ω)),
    (∀ (σ : Ω ≃ₐ[k] Ω) x y,
      e (TateModule.mapLinearMap (A.map σ.toAlgHom) x)
        (TateModule.mapLinearMap (A.map σ.toAlgHom) y) =
          (cyclotomicCharacter Ω p σ.toRingEquiv : ℤ_[p]) * e x y) ∧
      ∀ y, (∀ x, e x y = 0) → y = 0

private noncomputable def tateOfAlgEquiv {k Ω Ω' : Type} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] (A : SAV.AbVar k) (p : ℕ) [Fact p.Prime]
    (i : Ω ≃ₐ[k] Ω') : TateModule p (A.Point Ω) ≃ₗ[ℤ_[p]] TateModule p (A.Point Ω') where
  toLinearMap := TateModule.mapLinearMap (A.map i.toAlgHom)
  invFun := TateModule.mapLinearMap (A.map i.symm.toAlgHom)
  left_inv x := TateModule.ext fun n ↦ Subtype.ext (by
    change A.map i.symm.toAlgHom (A.map i.toAlgHom (TateModule.proj n x).val) = _
    rw [← A.map_comp]
    simpa using A.map_id (TateModule.proj n x).val)
  right_inv x := TateModule.ext fun n ↦ Subtype.ext (by
    change A.map i.toAlgHom (A.map i.symm.toAlgHom (TateModule.proj n x).val) = _
    rw [← A.map_comp]
    simpa using A.map_id (TateModule.proj n x).val)

/-- A field isomorphism transports the Tate form and its cyclotomic transformation law. -/
theorem HasTateForm.of_algEquiv {k Ω Ω' : Type} [Field k] [Field Ω] [Field Ω']
    [Algebra k Ω] [Algebra k Ω'] (A : SAV.AbVar k) (p : ℕ) [Fact p.Prime]
    [∀ i, HasEnoughRootsOfUnity Ω (p ^ i)] [∀ i, HasEnoughRootsOfUnity Ω' (p ^ i)]
    (i : Ω ≃ₐ[k] Ω') (h : HasTateForm A Ω' p) : HasTateForm A Ω p := by
  obtain ⟨e, he, hnd⟩ := h
  let E := tateOfAlgEquiv A p i
  refine ⟨e.comp E.toLinearMap E.toLinearMap, ?_, ?_⟩
  · intro σ x y
    let τ := i.symm.trans (σ.trans i)
    have hστ (z : Ω) : i (σ z) = τ (i z) := by
      simp [τ]
    have hcomp : i.toAlgHom.comp σ.toAlgHom = τ.toAlgHom.comp i.toAlgHom :=
      AlgHom.ext hστ
    have ht (z : TateModule p (A.Point Ω)) :
        E (TateModule.mapLinearMap (A.map σ.toAlgHom) z) =
          TateModule.mapLinearMap (A.map τ.toAlgHom) (E z) := by
      refine TateModule.ext fun n ↦ Subtype.ext ?_
      change A.map i.toAlgHom (A.map σ.toAlgHom (TateModule.proj n z).val) =
        A.map τ.toAlgHom (A.map i.toAlgHom (TateModule.proj n z).val)
      rw [← A.map_comp, ← A.map_comp, hcomp]
    have hchar := OAI.NumberTheory.Transcendence.Arith.Local.cyclotomicCharacter_eq p
      i.toRingEquiv.toRingHom σ.toRingEquiv τ.toRingEquiv hστ
    simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, ht, hchar]
    exact he τ (E x) (E y)
  · intro y hy
    apply E.injective
    rw [map_zero]
    refine hnd (E y) fun x ↦ ?_
    obtain ⟨z, rfl⟩ := E.surjective x
    exact hy z

/-- Transport a complex Tate form for the coefficient algebra induced by a field isomorphism
`ℂ_p ≃+* ℂ` to the given coefficient algebra on `ℂ_p`. -/
theorem HasTateForm.padicComplex_of_complex {k : Type} [Field k] (A : SAV.AbVar k)
    (p : ℕ) [Fact p.Prime] [Algebra k ℂ_[p]]
    (h : ∀ a : Algebra k ℂ, @HasTateForm k _ A ℂ _ a p _) : HasTateForm A ℂ_[p] p := by
  obtain ⟨i⟩ := nonempty_padicComplexRingEquiv p
  let : Algebra k ℂ := (i.toRingHom.comp (algebraMap k ℂ_[p])).toAlgebra
  let j : ℂ_[p] ≃ₐ[k] ℂ := AlgEquiv.ofRingEquiv (f := i) fun _ ↦ rfl
  exact HasTateForm.of_algEquiv A p j (h inferInstance)

open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base model_abVar)

/-- A polarization gives a nondegenerate pairing up to isogeny on the Tate module of
an abelian variety over a subfield of ℂₚ, equivariant with the cyclotomic twist. -/
theorem hasTateForm_padicComplex {k : Type} [Field k] (A : SAV.AbVar k)
    (p : ℕ) [Fact p.Prime] [Algebra k ℂ_[p]] : HasTateForm A ℂ_[p] p := by
  apply HasTateForm.padicComplex_of_complex
  intro a
  let := AGp.ExpTheory.assembled
  let := AGp.WeilTheory.assembled
  obtain ⟨m, hm⟩ := (model_abVar A).exists_mark_dim (base k ℂ)
  obtain ⟨P, hP⟩ := AGp.exists_weil (model_abVar A) (base k ℂ)
  exact exists_complexTatePairing_of_weil A m hm p P hP

end SectionConjecture.Standard
