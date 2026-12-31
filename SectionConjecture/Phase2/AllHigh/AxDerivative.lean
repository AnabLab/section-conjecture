import SectionConjecture.Phase2.AllHigh.AxDisk
import SectionConjecture.Phase2.FiniteProjection.Cone
import SectionConjecture.Phase2.AllHigh.Directions

/-! # The logarithmic derivative belongs to the Lie algebra of the smallest coset -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory
open scoped Topology MonObj

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection Module

/-- If a disk through the origin lies in a subgroup, its logarithmic derivative is tangent
to that subgroup at the origin. This is the restriction on the logarithm in §3,
`lem:ax-product`, lines 228–232. -/
theorem IsLogDisk.tangent {P : AbVar ℂ} {r : ℝ} {a : ℂ → P.Point ℂ} {v : ℂ → LieC P}
    (hd : IsLogDisk r a v) {B : AV.Subvariety P}
    (hB : Standard.IsGeodesicClosure (closure ((fun z => image (a z)) '' Metric.ball (0 : ℂ) r))
      0 B) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    v z ∈ tangentSpaceAt B.carrier 0 := by
  have hzero : shift (0 : P.Point ℂ) = 𝟙 P.sch := by
    change (𝟙 P.sch) / (base P ≫ 1) = _
    rw [MonObj.comp_one, div_one]
  have hmem {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) r) : image (a t) ∈ B.carrier := by
    have h := hB.subset
    rw [hzero, Over.id_left] at h
    exact h (subset_closure ⟨t, ht, rfl⟩)
  intro b hb
  rw [hzero, Over.id_left] at hb
  have hcont : ContinuousAt (fun t => image (a t - a z)) z := by
    simp_rw [← shift_image]
    exact (shift (a z)).left.continuous.continuousAt.comp
      (hd.2.2.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hz))
  have hder := hd.2.2.2.2 z hz b (Filter.Eventually.self_of_nhds hb).1
  have he : (fun t => (schemePt (a t - a z)).eval b) =ᶠ[𝓝 z] fun _ => 0 := by
    have heq : image (a z - a z) = image (0 : P.Point ℂ) := by rw [sub_self]
    rw [← heq] at hb
    filter_upwards [hcont.eventually hb, Metric.isOpen_ball.mem_nhds hz] with t ht ht'
    apply (FiniteProjection.eval_eq_zero_iff _ _).mpr
    exact ht.2 ⟨_, B.sub _ _ (hmem ht') (hmem hz), rfl⟩
  exact hder.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq he)

end SectionConjecture.Phase2.AllHigh
