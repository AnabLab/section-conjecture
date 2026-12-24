import SectionConjecture.Standard.LocalKummer
import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Transport of local Tate representations

The local Kummer comparison in draft §5 uses conjugation on the absolute Galois
groups and transport of points on the Tate modules.
-/

open CategoryTheory TauCeti
open OAI.NumberTheory.Transcendence (continuous_krull_iff eventually_krull_apply_eq)

noncomputable section

namespace SectionConjecture.Standard.TateTransport

variable {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']

local notation "Gbar[" M "]" => (AlgebraicClosure M ≃ₐ[M] AlgebraicClosure M)

section Galois

variable (e : L ≃ₐ[K] L') (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
  (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
    algebraMap L' (AlgebraicClosure L') (e x))

include he in
/-- The inverse closure comparison extends the inverse ground-field comparison. -/
theorem extends_symm (x : L') : E.symm (algebraMap L' (AlgebraicClosure L') x) =
    algebraMap L (AlgebraicClosure L) (e.symm x) := by
  apply E.injective
  rw [E.apply_symm_apply, he, e.apply_symm_apply]

include e E he in
private def conjugate (σ : Gbar[L']) : Gbar[L] :=
  AlgEquiv.ofRingEquiv (f := E.toRingEquiv.trans (σ.toRingEquiv.trans E.symm.toRingEquiv))
    (fun x ↦ by
      change E.symm (σ (E (algebraMap L (AlgebraicClosure L) x))) = _
      rw [he, σ.commutes, ← he, E.symm_apply_apply])

include e E he in
/-- Conjugation by the closure comparison, viewed as a continuous homomorphism
from the absolute Galois group of the target field to that of the source field. -/
def galMap : Field.absoluteGaloisGroup L' →ₜ* Field.absoluteGaloisGroup L where
  toFun := conjugate e E he
  map_one' := AlgEquiv.ext fun x ↦ E.symm_apply_apply x
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by
    change E.symm (AlgEquiv.toAlgHom σ (AlgEquiv.toAlgHom τ (E x))) =
      E.symm (AlgEquiv.toAlgHom σ (E (E.symm (AlgEquiv.toAlgHom τ (E x)))))
    rw [E.apply_symm_apply]
  continuous_toFun := by
    change Continuous (conjugate e E he)
    exact continuous_krull_iff.mpr fun x _ σ ↦ by
      filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (E x)) σ]
        with τ hτ
      exact congrArg E.symm hτ

/-- On elements, Galois transport is conjugation by the closure equivalence. -/
theorem galMap_apply (σ : Field.absoluteGaloisGroup L') (x : AlgebraicClosure L) :
    AlgEquiv.toAlgHom (galMap e E he σ) x = E.symm (AlgEquiv.toAlgHom σ (E x)) := rfl

/-- The forward and inverse conjugations compose to the identity on the source. -/
theorem galMap_apply_symm_apply (σ : Field.absoluteGaloisGroup L) :
    galMap e E he (galMap e.symm E.symm (extends_symm e E he) σ) = σ := by
  apply AlgEquiv.ext
  intro x
  change E.symm (E (AlgEquiv.toAlgHom σ (E.symm (E x)))) = AlgEquiv.toAlgHom σ x
  simp only [E.symm_apply_apply]

/-- The inverse and forward conjugations compose to the identity on the target. -/
theorem galMap_symm_apply_apply (σ : Field.absoluteGaloisGroup L') :
    galMap e.symm E.symm (extends_symm e E he) (galMap e E he σ) = σ := by
  apply AlgEquiv.ext
  intro x
  change E (E.symm (AlgEquiv.toAlgHom σ (E (E.symm x)))) = AlgEquiv.toAlgHom σ x
  simp only [E.apply_symm_apply]

end Galois

section Points

variable (A : SAV.AbVar K)
  (e : L ≃ₐ[K] L') (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
  (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
    algebraMap L' (AlgebraicClosure L') (e x))

/-- At the level of abelian-variety points, transport intertwines the conjugated action. -/
theorem act_map (σ : Field.absoluteGaloisGroup L')
    (P : A.Point (AlgebraicClosure L)) :
    A.act (K := L') σ (A.map E.toAlgHom P) =
      A.map E.toAlgHom (A.act (K := L) (galMap e E he σ) P) := by
  have hcomp : ((AlgEquiv.toAlgHom σ).restrictScalars K).comp E.toAlgHom =
      E.toAlgHom.comp ((AlgEquiv.toAlgHom (galMap e E he σ)).restrictScalars K) := by
    apply AlgHom.ext
    intro x
    change AlgEquiv.toAlgHom σ (E x) = E (AlgEquiv.toAlgHom (galMap e E he σ) x)
    rw [galMap_apply, E.apply_symm_apply]
  change A.map ((AlgEquiv.toAlgHom σ).restrictScalars K) (A.map E.toAlgHom P) =
    A.map E.toAlgHom (A.map ((AlgEquiv.toAlgHom (galMap e E he σ)).restrictScalars K) P)
  rw [← A.map_comp, ← A.map_comp, hcomp]

end Points

/-- Map of Tate representations induced by transporting points along the closure equivalence.
The source action is pulled back along the conjugation on absolute Galois groups. -/
def tateMap (A : SAV.AbVar K) (p : ℕ) [Fact p.Prime]
    (e : L ≃ₐ[K] L') (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
    (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
      algebraMap L' (AlgebraicClosure L') (e x)) :
    TopRep.res (galMap e E he).toMonoidHom (tateRep A L p) ⟶ tateRep A L' p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (A.map E.toAlgHom)
      cont := TateModule.continuous_iff.2 fun n ↦
        (TateModule.isLocallyConstant_proj n).comp (TateModule.levelMap (A.map E.toAlgHom) n)
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦
        Subtype.ext (act_map A e E he σ _).symm }

variable (A : SAV.AbVar K) (p : ℕ) [Fact p.Prime]
  (e : L ≃ₐ[K] L') (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
  (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
    algebraMap L' (AlgebraicClosure L') (e x))

/-- Transport on the Tate module is transport of the point in each coordinate. -/
theorem proj_tateMap (x : tateRep A L p) (n : ℕ) :
    (TateModule.proj n ((tateMap A p e E he).hom x) : A.Point (AlgebraicClosure L')) =
      A.map E.toAlgHom (TateModule.proj n (x : TateMod A L p)) := rfl

/-- Transport forward and back is the identity on the source Tate module. -/
theorem tateMap_symm_apply_apply (x : tateRep A L p) :
    (tateMap A p e.symm E.symm (extends_symm e E he)).hom ((tateMap A p e E he).hom x) = x := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  rw [proj_tateMap, proj_tateMap, ← A.map_comp,
    show E.symm.toAlgHom.comp E.toAlgHom = AlgHom.id K _ from
      AlgHom.ext E.symm_apply_apply, A.map_id]

/-- Transport back and forward is the identity on the target Tate module. -/
theorem tateMap_apply_symm_apply (x : tateRep A L' p) :
    (tateMap A p e E he).hom ((tateMap A p e.symm E.symm (extends_symm e E he)).hom x) = x := by
  apply TateModule.ext
  intro n
  apply Subtype.ext
  rw [proj_tateMap, proj_tateMap, ← A.map_comp,
    show E.toAlgHom.comp E.symm.toAlgHom = AlgHom.id K _ from
      AlgHom.ext E.apply_symm_apply, A.map_id]

open SAV

variable {A : AbVar K} {p : ℕ} [Fact p.Prime]

private def transportKummerTower (E : AlgebraicClosure L →ₐ[K] AlgebraicClosure L')
    (φ : Field.absoluteGaloisGroup L' →ₜ* Field.absoluteGaloisGroup L)
    (hact : ∀ (σ : Field.absoluteGaloisGroup L') (P : A.Point (AlgebraicClosure L)),
      A.act (K := L') σ (A.map E P) = A.map E (A.act (K := L) (φ σ) P))
    (Q : kummerTowers A L p) : kummerTowers A L' p :=
  ⟨fun n ↦ A.map E (Q.val n),
    fun n ↦ by rw [← map_nsmul, Q.property.1 n],
    fun σ ↦ by rw [hact, Q.property.2]⟩

private theorem map_kummerTowerClass_of_compatible
    (E : AlgebraicClosure L →ₐ[K] AlgebraicClosure L')
    (φ : Field.absoluteGaloisGroup L' →ₜ* Field.absoluteGaloisGroup L)
    (f : TopRep.res (φ : Field.absoluteGaloisGroup L' →* Field.absoluteGaloisGroup L)
      (tateRep A L p) ⟶ tateRep A L' p)
    (hact : ∀ (σ : Field.absoluteGaloisGroup L') (P : A.Point (AlgebraicClosure L)),
      A.act (K := L') σ (A.map E P) = A.map E (A.act (K := L) (φ σ) P))
    (hf : ∀ (x : tateRep A L p) (n : ℕ),
      (TateModule.proj n (f.hom x) : A.Point (AlgebraicClosure L')) =
        A.map E (TateModule.proj n (x : TateMod A L p)))
    (Q : kummerTowers A L p) :
    ContinuousCohomology.map φ f 1 (kummerTowerClass Q) =
      kummerTowerClass (transportKummerTower E φ hact Q) := by
  simp only [kummerTowerClass, AddMonoidHom.comp_apply]
  rw [map_cocycleClass φ f (continuous_tateRep A L p) (continuous_tateRep A L' p)]
  congr 1
  refine Subtype.ext (funext fun σ ↦ TateModule.ext fun n ↦ Subtype.ext ?_)
  change (TateModule.proj n (f.hom ((kummerCocycle Q).val (φ σ))) :
    A.Point (AlgebraicClosure L')) = _
  rw [hf]
  change A.map E (A.act (K := L) (φ σ) (Q.val n) - Q.val n) =
    A.act (K := L') σ (A.map E (Q.val n)) - A.map E (Q.val n)
  rw [map_sub, hact]

private theorem map_kummer_of_compatible [CharZero K]
    (e : L →ₐ[K] L') (E : AlgebraicClosure L →ₐ[K] AlgebraicClosure L')
    (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
      algebraMap L' (AlgebraicClosure L') (e x))
    (φ : Field.absoluteGaloisGroup L' →ₜ* Field.absoluteGaloisGroup L)
    (f : TopRep.res (φ : Field.absoluteGaloisGroup L' →* Field.absoluteGaloisGroup L)
      (tateRep A L p) ⟶ tateRep A L' p)
    (hact : ∀ (σ : Field.absoluteGaloisGroup L') (P : A.Point (AlgebraicClosure L)),
      A.act (K := L') σ (A.map E P) = A.map E (A.act (K := L) (φ σ) P))
    (hf : ∀ (x : tateRep A L p) (n : ℕ),
      (TateModule.proj n (f.hom x) : A.Point (AlgebraicClosure L')) =
        A.map E (TateModule.proj n (x : TateMod A L p)))
    (P : A.Point L) :
    ContinuousCohomology.map φ f 1 (kummer A L p P) = kummer A L' p (A.map e P) := by
  let Q : kummerTowers A L p := ⟨_, divTower_mem P⟩
  rw [kummer_eq P Q rfl, map_kummerTowerClass_of_compatible E φ f hact hf]
  refine (kummer_eq _ _ ?_).symm
  change A.map E (A.map (IsScalarTower.toAlgHom K L (AlgebraicClosure L)) P) =
    A.map (IsScalarTower.toAlgHom K L' (AlgebraicClosure L')) (A.map e P)
  rw [← A.map_comp, ← A.map_comp]
  exact congrArg (fun u : L →ₐ[K] AlgebraicClosure L' ↦ A.map u P) (AlgHom.ext he)

/-- Transport along an isomorphism of local fields sends the Kummer class of a point
to that of its image. The class is computed from the image of its division tower,
as required for the local Kummer comparison in draft §5, `lem:kcost`. -/
theorem map_kummer [CharZero K] (A : AbVar K) (p : ℕ) [Fact p.Prime]
    (e : L ≃ₐ[K] L') (E : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure L')
    (he : ∀ x : L, E (algebraMap L (AlgebraicClosure L) x) =
      algebraMap L' (AlgebraicClosure L') (e x))
    (P : A.Point L) :
    ContinuousCohomology.map (galMap e E he) (tateMap A p e E he) 1 (kummer A L p P) =
      kummer A L' p (A.map e.toAlgHom P) :=
  map_kummer_of_compatible e.toAlgHom E.toAlgHom he (galMap e E he) (tateMap A p e E he)
    (act_map A e E he) (proj_tateMap A p e E he) P

end SectionConjecture.Standard.TateTransport

end
