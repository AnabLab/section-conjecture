import SectionConjecture.LogBound.Extension.Models
import SectionConjecture.Standard.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Abelian

/-!
# Weil restriction of an abelian variety along a finite separable extension

For (7.big) (`eq:big`, layerfinite.tex l.114–118) the draft uses the Weil restriction
`B = Res_{K/ℚ} F` of an abelian variety `F/K`. openai/math constructs Weil restrictions of
quasi-projective group schemes along finite flat maps (`WeilTheory`, in the `AGp` convention of
`FunctionFieldBSD`). Here we bridge it to `SAV.AbVar`.

* `Restriction k K F`: a Weil restriction of the `AGp` model of `F` along `Spec K → Spec k`;
  one exists (`nonempty_restriction`), using projectivity of abelian varieties.
* `Restriction.abVar`: it is an abelian variety over `k` (proper, smooth, geometrically
  connected, hence geometrically integral).
* `Restriction.pointEquiv`: `B(L) ≃ F(K ⊗_k L)` for every `k`-algebra `L`, and in particular
  `B(k) ≃ F(K)` (`Restriction.rationalEquiv`).
-/

open CategoryTheory AlgebraicGeometry Limits SAV TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped MonObj

namespace SectionConjecture.Weil

noncomputable section

variable (k K : Type) [Field k] [Field K] [Algebra k K]

/-- The morphism `Spec K → Spec k`. -/
abbrev baseHom : Sp K ⟶ Sp k := Sp.map (algebraMap k K)

variable [FiniteDimensional k K] [Algebra.IsSeparable k K]

scoped instance : IsFinite (baseHom k K) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

scoped instance : Flat (baseHom k K) :=
  Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

scoped instance : Etale (baseHom k K) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr
    ⟨Algebra.FormallyEtale.of_isSeparable k K,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩)

/-- A Weil restriction of `F` along `Spec K → Spec k`, in openai/math's `AGp` convention
(`eq:big`). -/
structure Restriction (F : AbVar K) where
  /-- The restricted group scheme over `k`. -/
  R : AGp (Sp k)
  /-- Its universal property. -/
  res : WeilRes (baseHom k K) R (LogBound.Vertical.model F)

variable {k K}

theorem isQuasiProjective_model (F : AbVar K) :
    IsQuasiProjective (LogBound.Vertical.model F).alg.π :=
  (Standard.AbVar.isProjective F).isQuasiProjective

/-- Weil restrictions exist (openai/math's `WeilTheory`). -/
theorem nonempty_restriction (F : AbVar K) : Nonempty (Restriction k K F) := by
  obtain ⟨R, ⟨r⟩⟩ := WeilTheory.exists_res (baseHom k K) (LogBound.Vertical.model F)
    (isQuasiProjective_model F)
  exact ⟨⟨R, r⟩⟩

namespace Restriction

variable {F : AbVar K} (W : Restriction k K F)

theorem isProper : IsProper W.R.alg.π :=
  W.res.proper (LogBound.Vertical.model_abVar F)

omit [Algebra.IsSeparable k K] in
theorem smooth : Smooth W.R.alg.π := by
  have : Smooth (LogBound.Vertical.model F).alg.π := Standard.AbVar.smooth F
  have := isQuasiProjective_model F
  exact W.res.smooth

theorem geometricallyIntegral : GeometricallyIntegral W.R.alg.π :=
  W.R.good_iff_of_field.mp ⟨W.smooth, W.res.geo (LogBound.Vertical.model_abVar F)⟩

/-- The Weil restriction as an abelian variety over `k` (`eq:big`). -/
def abVar : AbVar k where
  sch := W.R.over
  proper := W.isProper
  integral := W.geometricallyIntegral
  group := W.R.overGrp

end Restriction

/-! ### Points -/

/-- Points of an abelian variety are transported along isomorphisms of algebras. -/
def _root_.SAV.AbVar.mapEquiv {k : Type} [Field k] (A : AbVar k) {M N : Type} [CommRing M]
    [Algebra k M] [CommRing N] [Algebra k N] (e : M ≃ₐ[k] N) : A.Point M ≃+ A.Point N where
  toFun := A.map e
  invFun := A.map e.symm
  left_inv x := by
    rw [← A.map_comp]
    convert A.map_id x
    ext; simp
  right_inv x := by
    rw [← A.map_comp]
    convert A.map_id x
    ext; simp
  map_add' := map_add _

omit [FiniteDimensional k K] [Algebra.IsSeparable k K] in
theorem isPullback_tensor (L : Type) [CommRing L] [Algebra k L] :
    IsPullback (Sp.map (Algebra.TensorProduct.includeRight.toRingHom : L →+* K ⊗[k] L))
      (Sp.map (algebraMap K (K ⊗[k] L))) (Sp.map (algebraMap k L)) (baseHom k K) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct k K L)).flip

namespace Restriction

variable {F : AbVar K} (W : Restriction k K F)

/-- Points of the Weil restriction as sections of the `AGp` model. -/
def pointSec (L : Type) [CommRing L] [Algebra k L] :
    W.abVar.Point L ≃+ Sec W.R (Sp.map (algebraMap k L)) :=
  Sec.pushOver.symm

/-- **The points of the Weil restriction**: `B(L) ≃ F(K ⊗_k L)` (`eq:big`). -/
def pointEquiv (L : Type) [CommRing L] [Algebra k L] :
    W.abVar.Point L ≃+ F.Point (K ⊗[k] L) :=
  (W.pointSec L).trans ((W.res.equiv (isPullback_tensor L)).trans
    (Sec.toPt.trans (LogBound.Vertical.points F _).symm))

/-- **Rational points of the Weil restriction**: `B(k) ≃ F(K)` (`eq:big`). -/
def rationalEquiv : W.abVar.Point k ≃+ F.Point K :=
  (W.pointEquiv k).trans (F.mapEquiv (Algebra.TensorProduct.rid k K K))

/-- The identification `B(L) ≃ F(K ⊗_k L)` is natural in `L`. -/
theorem pointEquiv_map {L M : Type} [CommRing L] [Algebra k L] [CommRing M] [Algebra k M]
    (φ : L →ₐ[k] M) (x : W.abVar.Point L) :
    W.pointEquiv M (W.abVar.map φ x) =
      F.map (Algebra.TensorProduct.map (AlgHom.id K K) φ) (W.pointEquiv L x) := by
  let ψ := Algebra.TensorProduct.map (AlgHom.id K K) φ
  have ha : Sp.map φ.toRingHom ≫ Sp.map (algebraMap k L) = Sp.map (algebraMap k M) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun c => φ.commutes c)
  have hb : Sp.map ψ.toRingHom ≫ Sp.map (algebraMap K (K ⊗[k] L)) =
      Sp.map (algebraMap K (K ⊗[k] M)) := by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun c => ψ.commutes c)
  have hw : Sp.map (Algebra.TensorProduct.includeRight.toRingHom : M →+* K ⊗[k] M) ≫
      Sp.map φ.toRingHom = Sp.map ψ.toRingHom ≫
        Sp.map (Algebra.TensorProduct.includeRight.toRingHom : L →+* K ⊗[k] L) := by
    rw [← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun l => by simp [ψ])
  have hs : W.pointSec M (W.abVar.map φ x) = Sec.pull (Sp.map φ.toRingHom) ha (W.pointSec L x) :=
    Sec.ext rfl
  have key : W.res.equiv (isPullback_tensor M) (W.pointSec M (W.abVar.map φ x)) =
      Sec.pull (Sp.map ψ.toRingHom) hb (W.res.equiv (isPullback_tensor L) (W.pointSec L x)) := by
    rw [hs, WeilRes.equiv_apply, WeilRes.equiv_apply,
      W.res.natural (isPullback_tensor L).w (isPullback_tensor M).w ha hb hw]
  change (LogBound.Vertical.points F _).symm
      (Sec.toPt (W.res.equiv (isPullback_tensor M) (W.pointSec M (W.abVar.map φ x)))) =
    F.map ψ ((LogBound.Vertical.points F _).symm
      (Sec.toPt (W.res.equiv (isPullback_tensor L) (W.pointSec L x))))
  rw [key, ← LogBound.Vertical.points_symm]
  congr 1

end Restriction

end

end SectionConjecture.Weil
