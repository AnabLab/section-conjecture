import SectionConjecture.Phase2.AllHigh.AxLog
import SectionConjecture.Standard.WeakComplexAx
import SectionConjecture.Phase2.AllHigh.AxCarrier
import SectionConjecture.Phase2.AllHigh.AxDerivative
import SectionConjecture.Phase2.AllHigh.AxIrreducible
import SectionConjecture.Phase2.AllHigh.AxSubgroup

/-! # The geodesic closure bound for a logarithmic disk -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory
namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

private theorem immersed_in_subspace {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {u v : ℂ → E} {r : ℝ} (hr : 0 < r) (hv0 : v 0 ≠ 0)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt u (v z) z)
    (U : Submodule ℂ E) (hv : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U) :
    DifferentiableOn ℂ u (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ u 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, u z - u 0 ∈ U := by
  have h0 := Metric.mem_ball_self (x := (0 : ℂ)) hr
  refine ⟨fun z hz => (h z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [(h 0 h0).hasFDerivAt.fderiv] at hx
    simpa [hv0] using hx
  · have : IsClosed (U : Set E) := U.closed_of_finiteDimensional
    have hq (t) (ht : t ∈ Metric.ball (0 : ℂ) r) :
        HasDerivAt (fun z => U.mkQL (u z)) 0 t := by
      have he : U.mkQL (v t) = 0 := Submodule.Quotient.mk_eq_zero U |>.mpr (hv t ht)
      exact he ▸ U.mkQL.hasFDerivAt.comp_hasDerivAt t (h t ht)
    intro z hz
    have he := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hq t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hq t ht).deriv) hz h0
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQL (u z - u 0) = 0
    rw [map_sub, sub_eq_zero]
    exact he

private theorem finrank_comap_equiv {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (U : Submodule ℂ W) :
    finrank ℂ (U.comap e.toLinearMap) = finrank ℂ U := by
  rw [Submodule.comap_equiv_eq_map_symm]
  exact (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective U).finrank_eq.symm

/-- Apply weak complex Ax to the immersed logarithm germ in §3, `lem:ax-product`
(`03-tangent.tex`, lines 228–246). Integration modulo `U` puts the logarithm in a
translate of `U`. The identity theorem recovers the original Zariski closure. -/
theorem ax_defect_lt_of_log_disk {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) (U : Submodule ℂ (LieC P))
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U) (B : AV.Subvariety P)
    (hB : Standard.IsGeodesicClosure (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r))
      0 B) :
    finrank ℂ (LieC B.variety) <
      dimN (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r)) + finrank ℂ U := by
  obtain ⟨ρ, hρ, hle, u, -, hlog⟩ := hd.exists_local_log
  let e := complexLieEquiv P
  let L := U.comap e.toLinearMap
  have hv : e.symm (v 0) ≠ 0 := by simpa using hd.2.2.1
  obtain ⟨hu, hi, hL⟩ := immersed_in_subspace hρ hv (fun z hz => (hlog z hz).2) L
    (fun z hz => by
      change e (e.symm (v z)) ∈ U
      rw [e.apply_symm_apply]
      exact hU z (Metric.ball_subset_ball hle hz))
  have hW : closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r) =
      closure ((fun t => image ((points P ℂ).symm
        ((model P).exp complexBase (u t)))) '' Metric.ball (0 : ℂ) ρ) := by
    rw [← hd.closure_image_ball_eq hρ hle]
    congr 1
    apply Set.image_congr
    intro z hz
    rw [(hlog z hz).1, AddEquiv.symm_apply_apply]
  have hax := Standard.weak_complex_ax P Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hρ) u hu hi L hL _ hW 0 B hB
  have hdim : finrank ℂ L = finrank ℂ U := finrank_comap_equiv e U
  rw [← B.variety_dim, ← finrank_lieC, ← dimN_eq hd.isIrreducible, hdim, finrank_self] at hax
  exact_mod_cast hax

private theorem defect_on_preimage {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup E] [Module ℂ E] (L : V →ₗ[ℂ] E)
    {r : ℝ} {v : ℂ → E} {n : ℕ}
    (h : ∀ F : Submodule ℂ E, (∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ F) →
      finrank ℂ V < n + finrank ℂ F)
    (U : Submodule ℂ E) (hU : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U)
    (hV : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ LinearMap.range L) :
    finrank ℂ V < n + finrank ℂ (U.comap L) := by
  apply lt_of_lt_of_le (h ((U.comap L).map L) _)
    (Nat.add_le_add_left (Submodule.finrank_map_le L (U.comap L)) _)
  intro z hz
  obtain ⟨x, hx⟩ := hV z hz
  exact ⟨x, show L x ∈ U from hx.symm ▸ hU z hz, hx⟩

private theorem disk_defect_on_subgroup {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) (B : AV.Subvariety P)
    (hB : Standard.IsGeodesicClosure (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r))
      0 B) (U : Submodule ℂ (LieC P)) (hU : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U) :
    finrank ℂ (LieC B.variety) <
      dimN (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r)) +
        finrank ℂ (U.comap (lieMap (represented_embedding B))) := by
  refine defect_on_preimage (lieMap (represented_embedding B))
    (fun F hF => ax_defect_lt_of_log_disk hd F hF B hB) U hU ?_
  intro z hz
  rw [← tangentSpaceAt_carrier_zero B (represented_embedding B)]
  exact hd.tangent hB hz

/-- Restrict the disk to the Lie algebra of its geodesic closure, and apply the defect
bound to this smaller subspace (`03-tangent.tex`, lines 226–248). -/
theorem exists_ax_disk_closure {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) (U : Submodule ℂ (LieC P))
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U) :
    ∃ (B : AV.Subvariety P) (V : Set B.variety.sch.left),
      IsClosed V ∧ IsIrreducible V ∧ image (0 : B.variety.Point ℂ) ∈ V ∧
      Set.MapsTo (represented_embedding B).choose.left V
        (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r)) ∧
      finrank ℂ (LieC B.variety) < dimN V +
        finrank ℂ (U.comap (lieMap (represented_embedding B))) := by
  let W := closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r)
  have h0 : image (0 : P.Point ℂ) ∈ W :=
    subset_closure ⟨0, Metric.mem_ball_self hd.1, congrArg image hd.2.1⟩
  obtain ⟨B, V, hB, hV, hVi, hz, hm, he⟩ :=
    exists_lift_to_geodesicClosure isClosed_closure hd.isIrreducible h0
  have hb := represented_embedding B
  have hi : hb.choose = B.varietyInclusion :=
    represented_unique hb.choose_spec (fun _ => rfl)
  refine ⟨B, V, hV, hVi, hz, ?_, ?_⟩
  · rw [hi]
    exact hm
  rw [he]
  exact disk_defect_on_subgroup hd B hB U hU

end SectionConjecture.Phase2.AllHigh
