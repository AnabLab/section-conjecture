import SectionConjecture.Phase2.AllHigh.AxSmooth
import SectionConjecture.LogBound.Extension.Models
import SectionConjecture.Phase2.AllHigh.EndomorphismRank
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison
import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic

/-! # Analytic charts on the smooth factors of the Ax fibre -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Filter SAV TopologicalSpace
open OAI.AlgebraicGeometry.Stratification.Basic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- A smooth complex point of the reduced structure on an irreducible closed subset has
expected tangent dimension, as in §3, `lem:ax-product`. -/
theorem isSmoothPoint_of_smoothAt {A : AbVar ℂ} (D : Closeds A.sch.left)
    (hDi : IsIrreducible (D : Set A.sch.left)) (w : A.Point ℂ)
    (a : (reducedClosedSubscheme D).pt ℂ) (ha : (reducedClosedSubschemeι D).pt a = schemePt w)
    (hs : (reducedClosedStructureMap A.sch.hom D).SmoothAt a.support) :
    IsSmoothPoint (D : Set A.sch.left) w := by
  let π := reducedClosedStructureMap A.sch.hom D
  have : LocallyOfFiniteType π := reducedClosedStructureMap_locallyOfFiniteType _ _
  have : IsIntegral (reducedClosedSubscheme D) := isIntegral_reducedClosedSubscheme hDi
  obtain ⟨e, he⟩ := exists_reducedClosedHomeomorph D
  obtain ⟨q, _⟩ := exists_tangentSpaceAt_equiv_reduced D w a ha
  have hpt : (reducedClosedSubschemeι D) a.support = image w := by
    rw [← Scheme.pt.support_pt, ha]
    exact congrArg (Additive.toMul w).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  refine ⟨?_, ?_⟩
  · rw [← hpt, ← he]
    exact (e a.support).property
  · rw [← q.finrank_eq, hs.finrank_tangent, hs.rdim_eq_of_irreducible]
    exact e.isHomeomorph.topologicalKrullDim_eq e

/-- The complex analytic fibre of the reduced structure over `Spec ℂ`. -/
abbrev ReducedAnalytic {A : AbVar ℂ} (D : Closeds A.sch.left) :=
  (reducedClosedStructureMap A.sch.hom D).An ⟨(spec ℂ ℂ).hom⟩

/-- A point of the reduced analytic fibre viewed in the ambient abelian variety. -/
def reducedAnalyticToPoint {A : AbVar ℂ} {D : Closeds A.sch.left}
    (a : ReducedAnalytic D) : A.Point ℂ :=
  Additive.ofMul (Over.homMk ((reducedClosedSubschemeι D).pt a.val).hom
    (congrArg Scheme.pt.hom a.property))

@[simp] theorem schemePt_reducedAnalyticToPoint {A : AbVar ℂ} {D : Closeds A.sch.left}
    (a : ReducedAnalytic D) :
    schemePt (reducedAnalyticToPoint a) = (reducedClosedSubschemeι D).pt a.val := rfl

/-- Smooth local coordinates on one factor in §3, `lem:ax-product`. A neighbourhood in
these coordinates lies over points of the factor with the expected tangent dimension. -/
theorem exists_smooth_factor_chart {A : AbVar ℂ} (D : Closeds A.sch.left)
    (hDi : IsIrreducible (D : Set A.sch.left)) (w : A.Point ℂ)
    (a : (reducedClosedSubscheme D).pt ℂ) (ha : (reducedClosedSubschemeι D).pt a = schemePt w)
    (hs : (reducedClosedStructureMap A.sch.hom D).SmoothAt a.support) :
    ∃ (x : ReducedAnalytic D) (C : Chart (ReducedAnalytic D)
        (Cn ((reducedClosedStructureMap A.sch.hom D).rdim a.support))),
      x.val = a ∧ reducedAnalyticToPoint x = w ∧ x ∈ C.source ∧
      ∀ᶠ t in 𝓝 (C x), t ∈ C.target ∧
        (reducedClosedStructureMap A.sch.hom D).SmoothAt (C.symm t).val.support ∧
        IsSmoothPoint (D : Set A.sch.left) (reducedAnalyticToPoint (C.symm t)) := by
  let π := reducedClosedStructureMap A.sch.hom D
  have : LocallyOfFiniteType π := reducedClosedStructureMap_locallyOfFiniteType _ _
  have hπ : π.pt a = ⟨(spec ℂ ℂ).hom⟩ := by
    change (reducedClosedSubschemeι D ≫ A.sch.hom).pt a = _
    rw [Scheme.pt.pt_comp, ha]
    exact Scheme.pt.ext (Additive.toMul w).w
  let x : ReducedAnalytic D := ⟨a, hπ⟩
  have hxw : reducedAnalyticToPoint x = w := by
    apply Additive.toMul.injective
    exact Over.OverMorphism.ext (congrArg Scheme.pt.hom ha)
  obtain ⟨C, hC⟩ := hs.exists_anChart (x := x)
  refine ⟨x, C, rfl, hxw, hC, ?_⟩
  have htarget := C.map_source hC
  have hc : Continuous fun b : ReducedAnalytic D ↦ b.val.support :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  have hsymm : Tendsto C.symm (𝓝 (C x)) (𝓝 x) := by
    simpa only [C.left_inv hC] using (C.symm_regAt htarget).continuousAt.tendsto
  have hnear : ∀ᶠ t in 𝓝 (C x), (C.symm t).val.support ∈ π.smoothLocus :=
    (hc.continuousAt.tendsto.comp hsymm).eventually
      (π.smoothLocus.isOpen.mem_nhds (Scheme.Hom.mem_smoothLocus.mpr hs.formal))
  filter_upwards [C.open_target.mem_nhds htarget, hnear] with t ht ht'
  have htS : π.SmoothAt (C.symm t).val.support :=
    ⟨π.fpAt _, Scheme.Hom.mem_smoothLocus.mp ht'⟩
  exact ⟨ht, htS, isSmoothPoint_of_smoothAt D hDi _ _
    (schemePt_reducedAnalyticToPoint _).symm htS⟩

private theorem reducedAnalytic_shift_pt {A : AbVar ℂ} {D : Closeds A.sch.left}
    (w : A.Point ℂ) (a : ReducedAnalytic D) :
    (reducedClosedSubschemeι D ≫ (shift w).left).pt a.val =
      schemePt (reducedAnalyticToPoint a - w) := by
  rw [Scheme.pt.pt_comp, ← schemePt_reducedAnalyticToPoint]
  exact Scheme.pt.ext (congrArg Over.Hom.left (point_comp_shift w (reducedAnalyticToPoint a)))

/-- The derivative of a smooth factor chart, translated to the identity, identifies the
coordinate space with the tangent subspace of the closed factor. Regular functions at
the identity compute this differential as in §3, `lem:ax-product`. -/
theorem exists_smooth_factor_chart_derivative {A : AbVar ℂ} (D : Closeds A.sch.left)
    {n : ℕ} (C : Chart (ReducedAnalytic D) (Cn n)) {y : Cn n} (hy : y ∈ C.target)
    (hs : (reducedClosedStructureMap A.sch.hom D).SmoothAt (C.symm y).val.support) :
    let q := fun t ↦ reducedAnalyticToPoint (C.symm t)
    ∃ L : Cn n ≃ₗ[ℂ] tangentSpaceAt (D : Set A.sch.left) (q y),
      ∀ b : A.sch.left.Raw, A.sch.left.RegAt (image (0 : A.Point ℂ)) b →
        AnalyticAt ℂ (fun t ↦ (schemePt (q t - q y)).eval b) y ∧
          ∀ u, fderiv ℂ (fun t ↦ (schemePt (q t - q y)).eval b) y u = (L u).val.raw b := by
  let q := fun t ↦ reducedAnalyticToPoint (C.symm t)
  let π := reducedClosedStructureMap A.sch.hom D
  let F := reducedClosedSubschemeι D ≫ (shift (q y)).left
  obtain ⟨e, he⟩ := exists_tangentSpaceAt_equiv_reduced D (q y) (C.symm y).val
    (schemePt_reducedAnalyticToPoint _).symm
  have hC : HolIsoAt (fun t ↦ C.symm t) y := C.symm.holIsoAt hy
  let L := (((tgModel y).symm.trans hC.tgEquiv).trans hs.tangentEquiv).trans e
  refine ⟨L, fun b hb ↦ ?_⟩
  have heval (t : Cn n) : (C.symm t).val.eval (F.rawMap b) = (schemePt (q t - q y)).eval b := by
    rw [← Scheme.pt.eval_pt, reducedAnalytic_shift_pt]
  have hsupport : F (C.symm y).val.support = image (0 : A.Point ℂ) := by
    rw [← Scheme.pt.support_pt, reducedAnalytic_shift_pt]
    change (schemePt (q y - q y)).support = _
    rw [sub_self]
    exact congrArg (Additive.toMul (0 : A.Point ℂ)).left
      (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hreg : (reducedClosedSubscheme D).RegAt (C.symm y).val.support (F.rawMap b) :=
    (hsupport.symm ▸ hb).map F _
  have hEvalHol : HolAt (fun z : ReducedAnalytic D ↦ z.val.eval (F.rawMap b)) (C.symm y) :=
    π.regAt_eval hreg
  have hCompHol : HolAt (fun t ↦ (C.symm t).val.eval (F.rawMap b)) y :=
    hEvalHol.comp hC.holAt
  change AnalyticAt ℂ (fun t ↦ (schemePt (q t - q y)).eval b) y ∧
    ∀ u, fderiv ℂ (fun t ↦ (schemePt (q t - q y)).eval b) y u = (L u).val.raw b
  rw [← funext heval]
  refine ⟨hCompHol.analyticAt, fun u ↦ ?_⟩
  change fderiv ℂ (fun t ↦ (C.symm t).val.eval (F.rawMap b)) y u =
    (e (hs.tangentEquiv (hC.tgEquiv ((tgModel y).symm u)))).val.raw b
  rw [he, Scheme.Hom.SmoothAt.tangentEquiv_apply, Scheme.Hom.tgToTangent_raw _ _ hreg,
    HolIsoAt.tgEquiv_apply, dHol_eval hC.holAt _ hEvalHol]
  exact (tgModel_symm_eval u hCompHol).symm

/-- Viewing a point of the reduced factor in the ambient analytic group is holomorphic. -/
theorem holAt_reducedAnalyticToPoint {A : AbVar ℂ} {D : Closeds A.sch.left}
    (a : ReducedAnalytic D) :
    HolAt (fun z : ReducedAnalytic D ↦
      LogBound.Vertical.points A ℂ (reducedAnalyticToPoint z)) a := by
  apply AGp.regAt_pt_iff.mpr
  exact ((reducedClosedSubschemeι D).regAt_pt a.val).comp regAt_subtype_val

/-- The inverse chart of a smooth factor gives a holomorphic map to the ambient analytic group
on the chart target. -/
theorem holAt_smooth_factor_chart {A : AbVar ℂ} {D : Closeds A.sch.left}
    {n : ℕ} (C : Chart (ReducedAnalytic D) (Cn n)) {y : Cn n} (hy : y ∈ C.target) :
    HolAt (fun t ↦ LogBound.Vertical.points A ℂ (reducedAnalyticToPoint (C.symm t))) y :=
  (holAt_reducedAnalyticToPoint (C.symm y)).comp (C.symm_regAt hy)

end SectionConjecture.Phase2.AllHigh
