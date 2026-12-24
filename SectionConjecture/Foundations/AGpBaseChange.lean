import SectionConjecture.Foundations.WeilRestriction
import SectionConjecture.Foundations.AbVarBaseChange

/-!
# Abelian varieties from `AGp` models and their base change

For (7.big) (`eq:big`, layerfinite.tex l.114–118) the Weil restriction `B = Res_{K/ℚ} F` is
split over `ℂ_p` in openai/math's `AGp` convention. To compare logarithms we need the
base changes of `B` and `F` in that convention as abelian varieties in the sense of `SAV`,
together with base-changed origin charts.

* `ofAGp`: an `AGp` abelian variety over a field as an `SAV.AbVar`, with
  `ofAGp.pointEquiv : (ofAGp G h).Point L ≃+ G.pt (base k L)`.
* `toBC`: points of `ofAGp G h` over an `Ω`-algebra `L` as points of the base change
  `ofAGp (G.baseChange t) _`, where `t : Spec Ω → Spec k`. It is additive by construction
  (through openai/math's cartesian arrow `G.cart t`).
* `OriginChart.toBC`: the base change `Ω ⊗[k] R` of an origin chart, and `HasLog.toBC`: the
  logarithm of a base-changed point is the `Ω`-linear extension of the logarithm.
-/

open CategoryTheory AlgebraicGeometry Limits SAV Filter Topology TensorProduct
open OAI.NumberTheory.Transcendence
open scoped MonObj

namespace SectionConjecture.AGpBC

open AV

noncomputable section

variable {k : Type} [Field k]

/-- An abelian variety in openai/math's `AGp` convention as an `SAV.AbVar` (`eq:big`). -/
def ofAGp (G : AGp (Sp k)) (h : G.AbVar) : AbVar k where
  sch := G.over
  proper := ((AGp.abVar_iff_of_field G).mp h).1
  integral := ((AGp.abVar_iff_of_field G).mp h).2
  group := G.overGrp

theorem ofAGp_sch (G : AGp (Sp k)) (h : G.AbVar) : (ofAGp G h).sch = G.over := rfl

/-- Points of `ofAGp G h` are points of `G`. -/
def pointEquiv (G : AGp (Sp k)) (h : G.AbVar) (L : Type) [CommRing L] [Algebra k L] :
    (ofAGp G h).Point L ≃+ G.pt (LogBound.Vertical.base k L) where
  toEquiv := Additive.toMul.trans (G.evalOver _)
  map_add' x y := G.evalOver_mul (Additive.toMul x) (Additive.toMul y)

theorem pointEquiv_val (G : AGp (Sp k)) (h : G.AbVar) {L : Type} [CommRing L] [Algebra k L]
    (x : (ofAGp G h).Point L) : (pointEquiv G h L x).val.hom = (Additive.toMul x).left :=
  rfl

variable (Ω : Type) [Field Ω] [Algebra k Ω]

/-- The base change of an `AGp` model along `Spec Ω → Spec k`. -/
abbrev bc (G : AGp (Sp k)) : AGp (Sp Ω) := G.baseChange (Sp.map (algebraMap k Ω))

/-- The base change as an `SAV.AbVar` over `Ω`. -/
abbrev ofBC (G : AGp (Sp k)) (h : G.AbVar) : AbVar Ω :=
  ofAGp (bc Ω G) (h.baseChange _)

variable {Ω} {L : Type} [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]

theorem base_pt :
    (Sp.map (algebraMap k Ω)).pt (LogBound.Vertical.base Ω L) = LogBound.Vertical.base k L := by
  apply Scheme.pt.ext
  change Sp.map (algebraMap Ω L) ≫ Sp.map (algebraMap k Ω) = Sp.map (algebraMap k L)
  rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]

variable (G : AGp (Sp k)) (h : G.AbVar)

/-- Base change of points along `Spec Ω → Spec k`, for an `Ω`-algebra `L` (`eq:big`). -/
def toBC : (ofAGp G h).Point L →+ (ofBC Ω G h).Point L :=
  ((pointEquiv G h L).trans (((G.cart _).pt (base_pt (k := k) (Ω := Ω) (L := L))).symm.trans
    (pointEquiv (bc Ω G) (h.baseChange _) L).symm)).toAddMonoidHom

theorem toBC_fst (x : (ofAGp G h).Point L) :
    (Additive.toMul (toBC G h x)).left ≫ pullback.fst G.alg.π (Sp.map (algebraMap k Ω)) =
      (Additive.toMul x).left := by
  set y := ((G.cart _).pt (base_pt (k := k) (Ω := Ω) (L := L))).symm (pointEquiv G h L x)
  have hy := congrArg (fun z => z.val.hom)
    (((G.cart _).pt (base_pt (k := k) (Ω := Ω) (L := L))).apply_symm_apply (pointEquiv G h L x))
  simp only [AGp.Cart.pt_val] at hy
  exact hy

omit [Algebra k L] [IsScalarTower k Ω L] in
theorem bc_ext {y y' : (ofBC Ω G h).Point L}
    (e : (Additive.toMul y).left ≫ pullback.fst G.alg.π (Sp.map (algebraMap k Ω)) =
      (Additive.toMul y').left ≫ pullback.fst G.alg.π (Sp.map (algebraMap k Ω))) : y = y' := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply pullback.hom_ext e
  exact (Over.w (Additive.toMul y)).trans (Over.w (Additive.toMul y')).symm

/-! ### Charts -/

variable {G h}

/-- The base change `Ω ⊗[k] R` of an affine chart of `ofAGp G h`. -/
abbrev chartBC (C : Chart (ofAGp G h)) : Chart (ofBC Ω G h) where
  R := Ω ⊗[k] C.R
  inclusion := Over.homMk (Chart.baseLeft (k := Ω) C) (by exact pullback.lift_snd _ _ _)
  isOpen := by
    change IsOpenImmersion (Chart.baseLeft (k := Ω) C)
    infer_instance

theorem chartBC_point (C : Chart (ofAGp G h)) (g : C.R →ₐ[k] L) :
    (chartBC (Ω := Ω) C).point (Chart.liftAlg C g) = toBC G h (C.point g) := by
  apply bc_ext
  have e := toBC_fst (Ω := Ω) (L := L) G h (C.point g)
  refine Eq.trans ?_ e.symm
  change (Spec.map (CommRingCat.ofHom (Chart.liftAlg (k := Ω) C g).toRingHom) ≫
    Chart.baseLeft C) ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      C.inclusion.left
  rw [Category.assoc, Chart.baseLeft, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 3
  ext r
  simp

/-- The base change of an origin chart of `ofAGp G h` (`eq:big`). -/
abbrev originBC (O : OriginChart (ofAGp G h)) : OriginChart (ofBC Ω G h) where
  toChart := chartBC O.toChart
  origin := Chart.liftAlg O.toChart ((Algebra.ofId k Ω).comp O.origin)
  point_origin := by
    rw [chartBC_point, ← Chart.map_point, O.point_origin, map_zero, map_zero]

omit [Algebra k L] [IsScalarTower k Ω L] in
theorem originBC_atZero (O : OriginChart (ofAGp G h)) {M : Type} [Field M] [Algebra Ω M]
    [Algebra k M] [IsScalarTower k Ω M] :
    (originBC (Ω := Ω) O).atZero M = Chart.liftAlg O.toChart (O.atZero M) := by
  apply Algebra.TensorProduct.ext'
  intro c r
  change Algebra.ofId Ω M (Chart.liftAlg O.toChart ((Algebra.ofId k Ω).comp O.origin)
    (c ⊗ₜ r)) = Chart.liftAlg O.toChart (O.atZero M) (c ⊗ₜ r)
  rw [Chart.liftAlg_tmul, Chart.liftAlg_tmul]
  simp [OriginChart.atZero, Algebra.ofId_apply, ← IsScalarTower.algebraMap_apply]

/-- The logarithm of a base-changed point in the base-changed chart is the `Ω`-linear
extension of the logarithm (`eq:big`). -/
theorem HasLog.toBC {M : Type} [NormedField M] [Algebra Ω M] [Algebra k M]
    [IsScalarTower k Ω M] {O : OriginChart (ofAGp G h)} {y : (ofAGp G h).Point M}
    {z : O.R → M} (hl : O.HasLog y z) :
    (originBC (Ω := Ω) O).HasLog (toBC G h y) (LinearMap.liftBaseChange Ω hl.linear) := by
  have hl' := hl
  obtain ⟨u, hu, hz⟩ := hl
  refine ⟨fun n => Chart.liftAlg O.toChart (u n), ?_, fun x => ?_⟩
  · filter_upwards [hu] with n hn
    change (chartBC (Ω := Ω) O.toChart).point _ = _
    rw [chartBC_point, hn, map_nsmul]
  rw [originBC_atZero]
  change Ω ⊗[k] O.R at x
  induction x with
  | tmul c r =>
    simp only [Chart.liftAlg_tmul, LinearMap.liftBaseChange_tmul, Algebra.smul_def]
    refine ⟨(hz r).1.const_mul _, ((hz r).2.const_mul (algebraMap Ω M c)).congr fun n => ?_⟩
    rw [← mul_sub, mul_div_assoc]
  | add x x' hx hx' =>
    simp only [map_add]
    refine ⟨hx.1.add hx'.1, (hx.2.add hx'.2).congr fun n => ?_⟩
    rw [add_sub_add_comm, add_div]

end

end SectionConjecture.AGpBC
