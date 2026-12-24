import SectionConjecture.Foundations.LogTransport
import SectionConjecture.Foundations.AbVarBridge
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Base change of an abelian variety, its points, charts and logarithms

Proposition 7.4 (`prop:omit`) is stated for an abelian variety `B/ℚ`, but its proof runs over
`ℚ̄`, and the Lean form `prop_omit` takes an abelian variety over an algebraically closed field.
To compare the defect `δ_p(B/ℚ)` of §5 (splitglobal.tex l.58–64) with the rank condition
`LogRankLE` used there, we base change `B` along a field extension `K → k`.

* `SAV.AbVar.baseChange`: the base change, via TauCeti's `AbelianVariety.baseChange`, with the
  same dimension (`baseChange_dim`).
* `toBaseChange`: points of `A` over a `k`-field `L` give points of the base change, natural in
  `L` (`map_toBaseChange`).
* `OriginChart.baseChange`: an origin chart `R` of `A` gives the origin chart `k ⊗[K] R`.
* `HasLog.baseChange`: the logarithm in the new chart is the `k`-linear extension of the old one.
-/

open CategoryTheory AlgebraicGeometry Limits SAV Filter Topology TensorProduct
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

noncomputable section

variable (K k : Type) [Field K] [Field k] [Algebra K k]

/-- The morphism `Spec k → Spec K`. -/
abbrev baseMap : Spec (.of k) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K k))

variable {K}

/-- The base change of an abelian variety along a field extension `K → k` (§5, Prop 7.4). -/
def _root_.SAV.AbVar.baseChange (A : AbVar K) : AbVar k := ofTC (A.toTC.baseChange k)

variable {k} (A : AbVar K)

theorem baseChange_sch : (A.baseChange k).sch = (Over.pullback (baseMap K k)).obj A.sch := rfl

/-- Base change along a field extension does not change the dimension. -/
theorem baseChange_dim : (A.baseChange k).dim = A.dim :=
  TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field A.sch.hom

variable {L : Type} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]

theorem spec_comp_baseMap :
    Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ baseMap K k =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

/-- The section `Spec L → Spec L ×_K Spec k` used to base change points. -/
def baseSection : SAV.spec k L ⟶ (Over.pullback (baseMap K k)).obj (SAV.spec K L) :=
  Over.homMk (pullback.lift (𝟙 _) (SAV.spec k L).hom (by
      rw [Category.id_comp]
      exact (spec_comp_baseMap (K := K) (k := k) (L := L)).symm))
    (by exact pullback.lift_snd _ _ _)

/-- A point of `A` over a `k`-field `L` as a point of the base change. -/
def toBaseChange : A.Point L →+ (A.baseChange k).Point L where
  toFun x := Additive.ofMul (baseSection (K := K) (k := k) (L := L) ≫
    (Over.pullback (baseMap K k)).map (Additive.toMul x))
  map_zero' := by
    change baseSection (K := K) (k := k) (L := L) ≫
      (Over.pullback (baseMap K k)).map (1 : SAV.spec K L ⟶ A.sch) = 1
    rw [Functor.map_one, MonObj.comp_one]
  map_add' x y := by
    let δ := baseSection (K := K) (k := k) (L := L)
    change δ ≫ (Over.pullback (baseMap K k)).map (Additive.toMul x * Additive.toMul y) =
      (δ ≫ (Over.pullback (baseMap K k)).map (Additive.toMul x)) *
        (δ ≫ (Over.pullback (baseMap K k)).map (Additive.toMul y))
    rw [Functor.map_mul, MonObj.comp_mul]

theorem toBaseChange_fst (x : A.Point L) :
    (Additive.toMul (toBaseChange (k := k) A x)).left ≫ pullback.fst A.sch.hom (baseMap K k) =
      (Additive.toMul x).left := by
  change (baseSection ≫ (Over.pullback (baseMap K k)).map (Additive.toMul x)).left ≫
    pullback.fst A.sch.hom (baseMap K k) = _
  rw [Over.comp_left, Category.assoc]
  change baseSection.left ≫ pullback.lift
    (pullback.fst (SAV.spec K L).hom (baseMap K k) ≫ (Additive.toMul x).left)
    (pullback.snd (SAV.spec K L).hom (baseMap K k)) _ ≫ pullback.fst A.sch.hom _ = _
  rw [pullback.lift_fst, ← Category.assoc]
  change pullback.lift (𝟙 _) (SAV.spec k L).hom _ ≫
    pullback.fst (SAV.spec K L).hom _ ≫ (Additive.toMul x).left = _
  rw [← Category.assoc, pullback.lift_fst, Category.id_comp]

omit [Algebra K L] [IsScalarTower K k L] in
/-- Points of the base change are determined by their image in `A`. -/
theorem baseChange_ext {y y' : (A.baseChange k).Point L}
    (h : (Additive.toMul y).left ≫ pullback.fst A.sch.hom (baseMap K k) =
      (Additive.toMul y').left ≫ pullback.fst A.sch.hom (baseMap K k)) : y = y' := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext h
  exact (Over.w (Additive.toMul y)).trans (Over.w (Additive.toMul y')).symm

theorem toBaseChange_injective : Function.Injective (toBaseChange (k := k) (L := L) A) := by
  intro x y h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [← toBaseChange_fst (k := k) A x, ← toBaseChange_fst (k := k) A y]
  exact congrArg (fun y => (Additive.toMul y).left ≫ pullback.fst A.sch.hom (baseMap K k)) h

/-- Base change of points is natural in the field. -/
theorem map_toBaseChange {M : Type} [Field M] [Algebra K M] [Algebra k M] [IsScalarTower K k M]
    (e : L →ₐ[k] M) (x : A.Point L) :
    (A.baseChange k).map e (toBaseChange A x) =
      toBaseChange A (A.map (e.restrictScalars K) x) := by
  apply baseChange_ext
  rw [toBaseChange_fst]
  change (specMap e ≫ Additive.toMul (toBaseChange A x)).left ≫ _ =
    (specMap (e.restrictScalars K) ≫ Additive.toMul x).left
  rw [Over.comp_left, Over.comp_left]
  exact (Category.assoc _ _ _).trans
    (congrArg (fun g => (specMap e).left ≫ g) (toBaseChange_fst (k := k) A x))

/-! ### Charts -/

namespace Chart

variable {A} (C : Chart A)

/-- `Spec (k ⊗[K] R) → Spec R`. -/
abbrev specRight : Spec (.of (k ⊗[K] C.R)) ⟶ Spec (.of C.R) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom)

/-- `Spec (k ⊗[K] R) → Spec k`. -/
abbrev specLeft : Spec (.of (k ⊗[K] C.R)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

theorem isPullback_spec :
    IsPullback (specLeft (k := k) C) (specRight (k := k) C) (baseMap K k) (SAV.spec K C.R).hom :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct K k C.R)

/-- The morphism `Spec (k ⊗[K] R) → A ×_K Spec k` of schemes. -/
def baseLeft : Spec (.of (k ⊗[K] C.R)) ⟶ pullback A.sch.hom (baseMap K k) :=
  pullback.lift (specRight C ≫ C.inclusion.left) (specLeft C) (by
    rw [Category.assoc, Over.w C.inclusion]
    exact (isPullback_spec (k := k) C).w.symm)

theorem isPullback_baseLeft :
    IsPullback (baseLeft (k := k) C) (specRight C) (pullback.fst _ _) C.inclusion.left := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback A.sch.hom (baseMap K k)).flip
  rw [baseLeft, pullback.lift_snd, Over.w C.inclusion]
  exact isPullback_spec C

instance : IsOpenImmersion (baseLeft (k := k) C) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_baseLeft C).flip C.isOpen

theorem specLeft_eq : specLeft (k := k) C =
    Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[K] C.R))) := rfl

/-- The base change `k ⊗[K] R` of an affine chart (Prop 7.4, `prop:omit`). -/
abbrev baseChange : Chart (A.baseChange k) where
  R := k ⊗[K] C.R
  inclusion := Over.homMk (baseLeft C) (by exact pullback.lift_snd _ _ _)
  isOpen := by
    change IsOpenImmersion (baseLeft (k := k) C)
    infer_instance

/-- The `k`-algebra map `k ⊗[K] R → L` induced by a `K`-algebra map `R → L`. -/
def liftAlg (g : C.R →ₐ[K] L) : (k ⊗[K] C.R) →ₐ[k] L :=
  Algebra.TensorProduct.lift (Algebra.ofId k L) g fun _ _ => Commute.all _ _

@[simp] theorem liftAlg_tmul (g : C.R →ₐ[K] L) (c : k) (r : C.R) :
    liftAlg (k := k) C g (c ⊗ₜ r) = algebraMap k L c * g r := by
  rw [liftAlg, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]

/-- Points of the base-changed chart are base changes of points of the chart. -/
theorem baseChange_point (g : C.R →ₐ[K] L) :
    (C.baseChange (k := k)).point (liftAlg C g) = toBaseChange A (C.point g) := by
  apply baseChange_ext
  have h := toBaseChange_fst (k := k) A (C.point g)
  refine Eq.trans ?_ h.symm
  change (Spec.map (CommRingCat.ofHom (liftAlg (k := k) C g).toRingHom) ≫ baseLeft C) ≫
    pullback.fst _ _ = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ C.inclusion.left
  rw [Category.assoc, baseLeft, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  ext r
  simp

end Chart

namespace OriginChart

variable {A} (O : OriginChart A)

/-- The base change of an origin chart (Prop 7.4, `prop:omit`). -/
abbrev baseChange : OriginChart (A.baseChange k) where
  toChart := O.toChart.baseChange
  origin := Chart.liftAlg O.toChart ((Algebra.ofId K k).comp O.origin)
  point_origin := by
    rw [Chart.baseChange_point, ← Chart.map_point, O.point_origin, map_zero, map_zero]

theorem baseChange_atZero :
    (O.baseChange (k := k)).atZero L = Chart.liftAlg O.toChart (O.atZero L) := by
  apply Algebra.TensorProduct.ext'
  intro c r
  simp only [atZero, AlgHom.comp_apply, Chart.liftAlg_tmul, Algebra.ofId_apply, map_mul,
    ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

variable {L : Type} [NormedField L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]

/-- The logarithm of a base-changed point in the base-changed chart is the `k`-linear
extension of the logarithm (§5, `δ_p`; Prop 7.4, `prop:omit`). -/
theorem HasLog.baseChange {y : A.Point L} {z : O.R → L} (h : O.HasLog y z) :
    (O.baseChange (k := k)).HasLog (toBaseChange A y) (LinearMap.liftBaseChange k h.linear) := by
  have hl := h
  obtain ⟨u, hu, hz⟩ := h
  refine ⟨fun n => Chart.liftAlg O.toChart (u n), ?_, fun x => ?_⟩
  · filter_upwards [hu] with n hn
    change (O.toChart.baseChange (k := k)).point _ = _
    rw [Chart.baseChange_point, hn, map_nsmul]
  rw [baseChange_atZero]
  change k ⊗[K] O.R at x
  induction x with
  | tmul c r =>
    simp only [Chart.liftAlg_tmul, LinearMap.liftBaseChange_tmul, Algebra.smul_def]
    refine ⟨(hz r).1.const_mul _, ((hz r).2.const_mul (algebraMap k L c)).congr fun n => ?_⟩
    rw [← mul_sub, mul_div_assoc]
  | add x x' hx hx' =>
    simp only [map_add]
    refine ⟨hx.1.add hx'.1, (hx.2.add hx'.2).congr fun n => ?_⟩
    rw [add_sub_add_comm, add_div]

end OriginChart

end

end SectionConjecture.AV
