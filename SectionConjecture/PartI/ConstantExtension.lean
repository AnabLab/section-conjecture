import OAI.AlgebraicGeometry.Foundations.Scheme.DifferentialTranscendenceDegree
import OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Minpoly.IsIntegrallyClosedIn
import TauCeti.RingTheory.TensorProduct.IsDomain
import SectionConjecture.PartI.CurveRestriction

/-!
# Extension of the constants of a curve

The pointed cover of Corollary 9.4 (`cor:full`) and Lemma 9.3 (`lem:fibre`)
is compared with its base change at a permitted place.
-/

namespace SectionConjecture.ConstantExtension

open scoped TensorProduct
open OAI.ArithmeticGeometry.Models.SpreadingOut.TensorDomain.Construction

noncomputable section

variable {K E k : Type} [Field K] [CharZero K] [Field E] [Algebra K E]
  [Field k] [Algebra K k]

omit [CharZero K] in
/-- The constant field is integrally closed in a curve function field. -/
theorem closed (hE : IsCurveFunctionField K E) : IsIntegrallyClosedIn K E :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap K E).injective,
    fun {x} hx ↦ hE.algClosed x hx.isAlgebraic⟩

/-- The tensor product defining the generic point of the base change is integral. -/
theorem tensor_domain (k : Type) [Field k] [Algebra K k] (hE : IsCurveFunctionField K E) :
    IsDomain (k ⊗[K] E) := by
  let j : AlgebraicClosure K →ₐ[K] Ω E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (Ω E) := j.toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (j.commutes x).symm
  have hd := TauCeti.linearDisjoint_fieldRange_of_isIntegrallyClosedIn
    (E := Ω E) (k' := AlgebraicClosure K) (closed hE)
  have : IsDomain (AlgebraicClosure K ⊗[K] E) :=
    IntermediateField.LinearDisjoint.isDomain'
      (fa := IsScalarTower.toAlgHom K (AlgebraicClosure K) (Ω E))
      (fb := IsScalarTower.toAlgHom K E (Ω E)) (IntermediateField.linearDisjoint_iff'.mpr hd)
  exact field_tensor_domain_of_algClosure K k E

/-- The extension remains geometrically integral after passing to fractions.
Thus the extended field of constants is algebraically closed in the function field. -/
private theorem constants (hE : IsCurveFunctionField K E)
    (L : Type) [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
    (x : L) (hx : IsAlgebraic k x) : x ∈ (algebraMap k L).range := by
  let A := AlgebraicClosure k
  have := tensor_domain A hE
  let e := (Algebra.TensorProduct.comm k (k ⊗[K] E) A).trans
    (Algebra.TensorProduct.cancelBaseChange K k k A E)
  have : IsDomain ((k ⊗[K] E) ⊗[k] A) := e.injective.isDomain e.toRingHom
  have := TauCeti.isDomain_tensorProduct_of_isLocalization
    (K := k) (nonZeroDivisors (k ⊗[K] E)) le_rfl L A
  have hm := mem_algebraicClosure_iff.mpr hx
  rw [TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct A] at hm
  exact IntermediateField.mem_bot.mp hm

open OAI.AlgebraicGeometry.Foundations.Scheme.DifferentialTranscendenceDegree

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The dimension of the generic point is unchanged. A basis of differentials
extends first across the tensor product and then across the localization. -/
theorem curve [CharZero k] (hE : IsCurveFunctionField K E)
    (L : Type) [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] :
    IsCurveFunctionField k L := by
  have : Algebra.EssFiniteType K E := IntermediateField.fg_top_iff.mp hE.fg
  have : Algebra.EssFiniteType (k ⊗[K] E) L :=
    Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors (k ⊗[K] E))
  have : Algebra.EssFiniteType k L := Algebra.EssFiniteType.comp k (k ⊗[K] E) L
  refine ⟨IntermediateField.fg_top_iff.mpr inferInstance, ?_, constants hE L⟩
  have : Algebra.FormallyEtale (k ⊗[K] E) L :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (k ⊗[K] E))
  let b := Module.Free.chooseBasis E (KaehlerDifferential K E)
  let c := (b.baseChange (k ⊗[K] E)).map
    (KaehlerDifferential.tensorKaehlerEquiv K k E (k ⊗[K] E))
  let d := (KaehlerDifferential.isBaseChange_of_formallyEtale k (k ⊗[K] E) L).basis c
  rw [← kaehler_rank_eq_trdeg_charZero, ← d.mk_eq_rank'', b.mk_eq_rank'',
    kaehler_rank_eq_trdeg_charZero, hE.trdeg_eq_one]

/-- Extend compatible embeddings on the original function field and the algebraic
constants simultaneously. Their tensor product is a field by geometric integrality
and algebraicity of the constants. -/
theorem extend (hE : IsCurveFunctionField K E)
    {C M N : Type} [Field C] [Algebra K C] [Algebra.IsAlgebraic K C]
    [Field M] [Algebra K M] [Algebra E M] [IsScalarTower K E M] [Algebra.IsAlgebraic E M]
    [Field N] [Algebra K N] [IsAlgClosed N]
    (u : C →ₐ[K] M) (v : C →ₐ[K] N) (j : E →ₐ[K] N) :
    ∃ e : M →+* N, (∀ x, e (algebraMap E M x) = j x) ∧ ∀ x, e (u x) = v x := by
  have := tensor_domain C hE
  have : IsDomain (E ⊗[K] C) := (Algebra.TensorProduct.comm K E C).toMulEquiv.isDomain
  have hfield := Algebra.TensorProduct.isField_of_isAlgebraic K E C
    (Or.inr (inferInstance : Algebra.IsAlgebraic K C))
  let p := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom K E M) u (fun _ _ ↦ mul_comm _ _)
  let q := Algebra.TensorProduct.lift j v (fun _ _ ↦ mul_comm _ _)
  have hp (x : E) (y : C) : p (x ⊗ₜ[K] y) = algebraMap E M x * u y :=
    Algebra.TensorProduct.lift_tmul (IsScalarTower.toAlgHom K E M) u (fun _ _ ↦ mul_comm _ _) x y
  have hq (x : E) (y : C) : q (x ⊗ₜ[K] y) = j x * v y :=
    Algebra.TensorProduct.lift_tmul j v (fun _ _ ↦ mul_comm _ _) x y
  let : Algebra (E ⊗[K] C) M := p.toAlgebra
  let : Algebra (E ⊗[K] C) N := q.toAlgebra
  have : IsScalarTower E (E ⊗[K] C) M := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap E M a = p (a ⊗ₜ[K] (1 : C))
    rw [hp, map_one, mul_one]
  have : Algebra.IsAlgebraic (E ⊗[K] C) M :=
    Algebra.IsAlgebraic.extendScalars (algebraMap E (E ⊗[K] C)).injective
  let : Field (E ⊗[K] C) := hfield.toField
  let f : M →ₐ[E ⊗[K] C] N := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h : f (p (x ⊗ₜ[K] 1)) = q (x ⊗ₜ[K] 1) := f.commutes _
    rw [hp, hq, map_one, map_one, mul_one, mul_one] at h
    exact h
  · have h : f (p (1 ⊗ₜ[K] x)) = q (1 ⊗ₜ[K] x) := f.commutes _
    rw [hp, hq, map_one, map_one, one_mul, one_mul] at h
    exact h

omit [CharZero K] in
/-- Inside any overfield the field of fractions of the tensor product is
the compositum of the two factors. -/
theorem compositum {L N : Type} [Field L] [Field N] [Algebra k L] [Algebra L N]
    [Algebra k N] [IsScalarTower k L N]
    [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L]
    (j : E →+* N)
    (hj : ∀ x, j x = algebraMap L N (algebraMap (k ⊗[K] E) L (1 ⊗ₜ[K] x))) :
    (algebraMap L N).fieldRange = (algebraMap k N).fieldRange ⊔ j.fieldRange := by
  let S := (algebraMap k N).fieldRange ⊔ j.fieldRange
  have hk (a : k) : algebraMap k N a ∈ S := le_sup_left (α := Subfield N) ⟨a, rfl⟩
  have he (x : E) : j x ∈ S := le_sup_right (α := Subfield N) ⟨x, rfl⟩
  have hm (r : k ⊗[K] E) : algebraMap L N (algebraMap (k ⊗[K] E) L r) ∈ S := by
    induction r using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
    | tmul a b =>
      have h := S.mul_mem (hk a) (he b)
      rw [hj, IsScalarTower.algebraMap_apply k L N, IsScalarTower.algebraMap_apply k
        (k ⊗[K] E) L, ← map_mul, ← map_mul] at h
      simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (k ⊗[K] E) a
    rw [map_div₀]
    exact S.div_mem (hm x) (hm y)
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap k L a, (IsScalarTower.algebraMap_apply k L N a).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (hj x).symm⟩

/-- Realize the base change inside the chosen algebraic closure, respecting
the prescribed embedding of the old algebraic constants (Corollary 9.4). -/
theorem realize {F : Type} [Field F] [Algebra K F] (E : IntermediateField F (Ω F))
    (hE : IsCurveFunctionField K E) {A : Type} [Field A] [Algebra k A] [IsAlgClosure k A]
    (t : Kbar K F →+* A)
    (ht : (algebraMap k A).comp (algebraMap K k) = t.comp (algebraMap K (Kbar K F)))
    (L : Type) [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L]
    [IsScalarTower k (k ⊗[K] E) L] [IsFractionRing (k ⊗[K] E) L] :
    ∃ (e : Ω F →+* Ω L) (w : A ≃ₐ[k] Kbar k L),
      (∀ x : Kbar K F, e x = (w (t x) : Ω L)) ∧
      (algebraMap L (Ω L)).fieldRange =
        (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e := by
  let : Algebra K L := ((algebraMap k L).comp (algebraMap K k)).toAlgebra
  have : IsScalarTower K k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K (k ⊗[K] E) L :=
      IsScalarTower.of_algebraMap_eq (S := k ⊗[K] E) fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K k L, IsScalarTower.algebraMap_apply k (k ⊗[K] E) L,
      IsScalarTower.algebraMap_apply K k (k ⊗[K] E)]
  let j := (IsScalarTower.toAlgHom K L (Ω L)).comp
    ((IsScalarTower.toAlgHom K (k ⊗[K] E) L).comp
      (Algebra.TensorProduct.includeRight : E →ₐ[K] k ⊗[K] E))
  let w := IsAlgClosure.equiv k A (Kbar k L)
  let v : Kbar K F →ₐ[K] Ω L := {
    toRingHom := ((Kbar k L).val.toRingHom.comp w.toRingHom).comp t
    commutes' := fun a ↦ by
      change (w (t (algebraMap K (Kbar K F) a)) : Ω L) = _
      rw [← show algebraMap k A (algebraMap K k a) = t (algebraMap K (Kbar K F) a)
        from DFunLike.congr_fun ht a, w.commutes]
      exact (IsScalarTower.algebraMap_apply K k (Ω L) a).symm }
  have : Algebra.IsAlgebraic E (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) E
  have : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨e, he, hc⟩ := extend hE (Kbar K F).val v j
  refine ⟨e, w, hc, ?_⟩
  have hr : E.toSubfield.map e = j.toRingHom.fieldRange := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (he ⟨y, hy⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, he y⟩
  rw [hr]
  exact compositum (K := K) (k := k) (L := L) j.toRingHom (fun _ ↦ rfl)

end
end SectionConjecture.ConstantExtension
