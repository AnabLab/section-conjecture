import SectionConjecture.Phase2.AllHigh.AxCarrier
import SectionConjecture.Phase2.AllHigh.AxDerivative
import SectionConjecture.Phase2.AllHigh.AxIrreducible
import SectionConjecture.Phase2.AllHigh.AxSubgroup

/-! # The geodesic closure bound for a logarithmic disk -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory
namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

/-- The passage from a logarithmic disk to Ax's defect bound in §3, `lem:ax-product`
(`03-tangent.tex`, lines 228–246). This needs further decomposition. Lift the disk at the
identity through a local exponential chart. The derivative of the lift is `v`, so the
lift lies in `U`. Its nonzero initial derivative gives an embedded analytic curve germ.
Shrinking preserves its Zariski closure by the identity theorem. Apply Habegger–Pila,
*O-minimality and certain atypical intersections*, Theorem 5.3, to this germ of dimension
one. The general Ax theorem for analytic subsets still needs to be isolated as a standard
result. OAI provides the exponential chart in `AGp.isExponential`. -/
theorem ax_defect_lt_of_log_disk {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ}
    {v : ℂ → LieC P} (hd : IsLogDisk r a v) (U : Submodule ℂ (LieC P))
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) r, v z ∈ U) (B : AV.Subvariety P)
    (hB : Standard.IsGeodesicClosure (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r))
      0 B) :
    finrank ℂ (LieC B.variety) <
      dimN (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r)) + finrank ℂ U := by
  sorry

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
