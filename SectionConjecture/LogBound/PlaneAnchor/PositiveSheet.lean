import SectionConjecture.LogBound.PlaneAnchor.SheetWindow
import SectionConjecture.LogBound.PlaneAnchor.RadialProduct

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open Filter Topology Node
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

/-- Choose the closed segment before lifting its punctured part to
logarithmic time. The lift uses exactly the supplied logarithm. -/
theorem positive_sheet {S G : Type} [TopologicalSpace S] [TopologicalSpace G]
    {p : S} {g : G} {V : Set (S × G × ℂ)} (hV : V ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ y : C(I, ↥V),
      (∀ t, (y t).val = (p, g, (t : ℂ) * w)) ∧
      ∀ z : I → ℂ, ContinuousOn z (Set.Ioi 0) →
        (∀ t, 0 < t → z t = (Real.log ((t : ℝ) * w) : ℂ) / spin) →
        ∃ l : C(↥(Set.Ioi (0 : I)), ↥(sheetDomain V)),
          ∀ t, (l t).val = ((y t.val).val, z t.val) := by
  -- The time axis through the base point meets `V` in a disc around zero.
  have hφ : Continuous fun c : ℂ => (p, g, c) := by fun_prop
  have hpre : (fun c : ℂ => (p, g, c)) ⁻¹' V ∈ 𝓝 (0 : ℂ) := hφ.continuousAt.preimage_mem_nhds hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [Ioo_mem_nhdsGT hr] with w ⟨hw, hwr⟩
  have mem (t : I) : (p, g, (t : ℂ) * w) ∈ V := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg t.2.1, Real.norm_of_nonneg hw.le]
    exact (mul_le_of_le_one_left hw.le t.2.2).trans_lt hwr
  let y : C(I, ↥V) := ⟨fun t => ⟨(p, g, (t : ℂ) * w), mem t⟩, by fun_prop⟩
  refine ⟨y, fun t => rfl, fun z hz hlog => ?_⟩
  have turn : spin ≠ 0 := by simp [spin, Real.pi_ne_zero, Complex.I_ne_zero]
  have hq (t : I) (ht : 0 < t) : Puiseux.q (z t) = (t : ℂ) * w := by
    rw [hlog t ht, Puiseux.q, show (2 * Real.pi * Complex.I : ℂ) = spin from rfl,
      mul_div_cancel₀ _ turn, ← Complex.ofReal_exp,
      Real.exp_log (mul_pos (unitInterval.coe_pos.mpr ht) hw), Complex.ofReal_mul]
  refine ⟨⟨fun t => ⟨((y t.val).val, z t.val), (y t.val).2, hq t.val t.2⟩, ?_⟩, fun t => rfl⟩
  exact ((y.continuous.comp continuous_subtype_val).subtype_val.prodMk
    hz.domRestrict).subtype_mk _

end SectionConjecture.LogBound.PlaneAnchor.Transport
