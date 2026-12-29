import SectionConjecture.Phase2.AllHigh.AxDisk
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The Zariski closure of a logarithmic disk -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Filter SAV TopologicalSpace
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- Regular functions on the abelian variety restrict to holomorphic functions along a disk. -/
theorem IsLogDisk.differentiableAt_eval {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) {z : ℂ} (hz : z ∈ Metric.ball 0 r)
    {b : P.sch.left.Raw} (hb : P.sch.left.RegAt (image (a z)) b) :
    DifferentiableAt ℂ (fun t ↦ (schemePt (a t)).eval b) z := by
  let φ := (shift (-(a z))).left
  have hφ : φ (image (0 : P.Point ℂ)) = image (a z) := by
    change (shift (-(a z))).left (image (0 : P.Point ℂ)) = _
    rw [shift_image, zero_sub, neg_neg]
  have hreg : P.sch.left.RegAt (image (0 : P.Point ℂ)) (φ.rawMap b) :=
    (hφ.symm ▸ hb).map φ _
  have hpt (t : ℂ) : φ.pt (schemePt (a t - a z)) = schemePt (a t) := by
    apply Scheme.pt.ext
    have h := point_comp_shift (-(a z)) (a t - a z)
    rw [sub_neg_eq_add, sub_add_cancel] at h
    exact congrArg Over.Hom.left h
  have heval (t : ℂ) : (schemePt (a t - a z)).eval (φ.rawMap b) = (schemePt (a t)).eval b := by
    rw [← Scheme.pt.eval_pt, hpt]
  simpa only [heval] using (hd.2.2.2.2 z hz _ hreg).differentiableAt

private theorem mem_closed_iff_eval_rawOf {P : AbVar ℂ} (D : Closeds P.sch.left)
    (U : P.sch.left.affineOpens) (x : P.Point ℂ) (hx : image x ∈ U.1) :
    image x ∈ (D : Set P.sch.left) ↔
      ∀ b ∈ (Scheme.IdealSheafData.vanishingIdeal D).ideal U,
        (schemePt x).eval (P.sch.left.rawOf U.1 b) = 0 := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  have hs : (schemePt x).support = image x :=
    congrArg (Additive.toMul x).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hD : (I.support : Set P.sch.left) = (D : Set P.sch.left) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal D
  rw [← hD]
  change image x ∈ I.support ↔ _
  rw [I.mem_support_iff_of_mem hx, Scheme.mem_zeroLocus_iff]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  have hb : image x ∈ P.sch.left.basicOpen b ↔
      (schemePt x).eval (P.sch.left.rawOf U.1 b) ≠ 0 := by
    rw [Scheme.pt.eval_ne_zero_iff, hs, P.sch.left.rawOf_apply _ hx]
    exact P.sch.left.mem_basicOpen b _ hx
  exact (not_congr hb).trans not_ne_iff

private theorem IsLogDisk.image_subset_of_eventually_mem {P : AbVar ℂ} {r : ℝ}
    {a : ℂ → P.Point ℂ} {v : ℂ → LieC P} (hd : IsLogDisk r a v)
    {D : Set P.sch.left} (hD : IsClosed D) {x : ℂ} (hx : x ∈ Metric.ball 0 r)
    (hnear : ∀ᶠ t in 𝓝 x, image (a t) ∈ D) :
    (fun z ↦ image (a z)) '' Metric.ball (0 : ℂ) r ⊆ D := by
  let F (z : ℂ) := image (a z)
  let B := Metric.ball (0 : ℂ) r
  let O := interior (B ∩ F ⁻¹' D)
  have hO : IsOpen O := isOpen_interior
  have hsub : O ⊆ B ∩ F ⁻¹' D := interior_subset
  have hxO : x ∈ O := mem_interior_iff_mem_nhds.mpr
    (inter_mem (Metric.isOpen_ball.mem_nhds hx) hnear)
  have hclosure : closure O ∩ B ⊆ O := by
    rintro z ⟨hzO, hzB⟩
    obtain ⟨U, hU⟩ := Scheme.IdealSheafData.exists_mem_affine (F z)
    have hzN : B ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hzB
    have hf : ContinuousAt F z := hd.2.2.2.1.continuousAt hzN
    obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp
      (inter_mem hzN (hf.preimage_mem_nhds (U.1.isOpen.mem_nhds hU)))
    obtain ⟨t, htB, htO⟩ := mem_closure_iff_nhds.mp hzO _ (Metric.ball_mem_nhds z hε)
    let C : Closeds P.sch.left := ⟨D, hD⟩
    have H : Metric.ball z ε ⊆ F ⁻¹' D := by
      intro y hy
      apply (mem_closed_iff_eval_rawOf C U (a y) (hsmall hy).2).mpr
      intro b hb
      let f (z : ℂ) := (schemePt (a z)).eval (P.sch.left.rawOf U.1 b)
      have hdiff : DifferentiableOn ℂ f (Metric.ball z ε) := fun q hq ↦
        (hd.differentiableAt_eval (hsmall hq).1
          (P.sch.left.regOn_rawOf U.1 b _ (hsmall hq).2)).differentiableWithinAt
      have hzero : f =ᶠ[𝓝 t] 0 := by
        filter_upwards [hO.mem_nhds htO, Metric.isOpen_ball.mem_nhds htB] with q hqO hqB
        exact (mem_closed_iff_eval_rawOf C U (a q) (hsmall hqB).2).mp (hsub hqO).2 b hb
      exact (hdiff.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z ε).isPreconnected htB hzero hy
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds z hε)
      fun y hy ↦ ⟨(hsmall hy).1, H hy⟩)
  have hBO : B ⊆ O := (convex_ball (0 : ℂ) r).isPreconnected.subset_of_closure_inter_subset
    hO ⟨x, hx, hxO⟩ hclosure
  exact Set.image_subset_iff.mpr fun _ hy ↦ (hsub (hBO hy)).2

/-- The Zariski closure of a logarithmic disk is irreducible by analytic continuation of
local regular equations. -/
theorem IsLogDisk.isIrreducible {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) :
    IsIrreducible (closure ((fun z ↦ image (a z)) '' Metric.ball (0 : ℂ) r)) := by
  apply IsIrreducible.closure
  refine ⟨(Metric.nonempty_ball.mpr hd.1).image _, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro D E hD hE hcover
  by_cases h : (fun z ↦ image (a z)) '' Metric.ball (0 : ℂ) r ⊆ D
  · exact Or.inl h
  · right
    obtain ⟨_, ⟨t, ht, rfl⟩, htD⟩ := Set.not_subset.mp h
    have htN : Metric.ball (0 : ℂ) r ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
    have htC := (hd.2.2.2.1.continuousAt htN).preimage_mem_nhds (hD.isOpen_compl.mem_nhds htD)
    apply hd.image_subset_of_eventually_mem hE ht
    filter_upwards [htN, htC] with q hq hqD
    exact (hcover ⟨q, hq, rfl⟩).resolve_left hqD

/-- Shrinking a logarithmic disk about its centre preserves its Zariski closure. -/
theorem IsLogDisk.closure_image_ball_eq {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) {r' : ℝ} (hpos : 0 < r') (hle : r' ≤ r) :
    closure ((fun z ↦ image (a z)) '' Metric.ball (0 : ℂ) r') =
      closure ((fun z ↦ image (a z)) '' Metric.ball (0 : ℂ) r) := by
  refine le_antisymm (closure_mono (Set.image_mono (Metric.ball_subset_ball hle))) ?_
  apply closure_minimal _ isClosed_closure
  apply hd.image_subset_of_eventually_mem isClosed_closure (Metric.mem_ball_self hd.1)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hpos] with t ht
  exact subset_closure ⟨t, ht, rfl⟩

end SectionConjecture.Phase2.AllHigh
