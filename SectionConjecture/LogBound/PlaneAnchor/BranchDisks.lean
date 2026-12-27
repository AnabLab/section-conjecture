import SectionConjecture.LogBound.PlaneAnchor.TreeChart
import OAI.NumberTheory.Transcendence.Geo.An.Immersion
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Metric Topology OAI.NumberTheory.Transcendence.Analytic

/-- Multiplication by a nonzero scalar is a holomorphic isomorphism near every point. -/
private lemma holIsoAt_const_smul {c : ℂ} (hc : c ≠ 0) (z : Cn 1) :
    HolIsoAt (fun w : Cn 1 => c • w) z := by
  have h (a : ℂ) (w : Cn 1) : HolAt (fun v : Cn 1 => a • v) w :=
    holAt_of_analyticAt analyticAt_id.fun_const_smul
  exact ⟨h c z, fun v => c⁻¹ • v, h _ _, .of_forall fun v => inv_smul_smul₀ hc v,
    .of_forall fun v => smul_inv_smul₀ hc v⟩

/-- Simultaneously restrict the germs on one normalization component.
The cut at each branch may carry any prescribed complex phase. -/
theorem branch_disks {J : Type} [TopologicalSpace J] [T2Space J] [Plots J]
    {S : Set J} [Finite S] (b : S → Cn 1 → J)
    (center : ∀ i : S, b i 0 = i.val) (germ : ∀ i, HolIsoAt (b i) 0)
    (V : S → Set J) (near : ∀ i : S, V i ∈ 𝓝 i.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : S → ℂ, (∀ i, u i ≠ 0) → (∀ i, ‖u i‖ ≤ r) →
      ∃ D : ∀ i : S, Disk i,
        (∀ i (z : Cn 1), ‖z‖ ≤ 1 → (D i).chart z = b i (u i • z)) ∧
        (∀ i, MapsTo (D i).chart (closedBall 0 1) (V i)) ∧
        (∀ i, InjOn (D i).chart (closedBall 0 1)) ∧
        (∀ i, IsOpen ((D i).chart '' ball 0 1)) ∧
        ∀ i j, i ≠ j →
          Disjoint ((D i).chart '' closedBall 0 1) ((D j).chart '' closedBall 0 1) := by
  obtain ⟨U, hU, hd⟩ := (Set.toFinite S).t2_separation
  choose s hs hinj using fun i => (germ i).holImmersionAt.injOn
  have ev (i : S) : ∀ᶠ z in 𝓝 (0 : Cn 1),
      HolIsoAt (b i) z ∧ b i z ∈ V i ∧ b i z ∈ U i ∧ z ∈ s i := by
    have hc := (germ i).holAt.continuousAt.tendsto
    rw [center] at hc
    filter_upwards [(germ i).eventually, hc.eventually_mem (near i),
      hc.eventually_mem ((hU i).2.mem_nhds (hU i).1), hs i] with z h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.mp (Filter.eventually_all.mpr ev)
  refine ⟨r, hr, fun u hu hur => ?_⟩
  have hmem (i : S) {z : Cn 1} (hz : ‖z‖ ≤ 1) : u i • z ∈ closedBall (0 : Cn 1) r := by
    rw [mem_closedBall_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hur i)
  have hiso (i : S) {z : Cn 1} (hz : ‖z‖ ≤ 1) : HolIsoAt (fun w => b i (u i • w)) z :=
    (hball (hmem i hz) i).1.comp (holIsoAt_const_smul (hu i) z)
  have hn (i : S) (z : Cn 1) (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) : b i (u i • z) ∉ S := by
    intro hS
    by_cases hj : b i (u i • z) = i.val
    · refine hz ((smul_eq_zero_iff_right (hu i)).mp ?_)
      exact hinj i (hball (hmem i hz1) i).2.2.2 (hball (mem_closedBall_self hr.le) i).2.2.2
        (hj.trans (center i).symm)
    · exact Set.disjoint_left.mp (hd hS i.2 hj) (hU _).1 (hball (hmem i hz1) i).2.2.1
  have key (i : S) : ∃ D : Disk i, ∀ z : Cn 1, ‖z‖ ≤ 1 → D.chart z = b i (u i • z) :=
    ⟨Disk.ofUnit (fun z => b i (u i • z))
      (fun z hz => (hiso i hz).holAt.continuousAt.continuousWithinAt)
      (by simp only [smul_zero]; exact center i) (hn i) (hiso i (by simp)),
      fun z hz => Disk.ofUnit_eq _ _ _ _ _ hz⟩
  choose D hD using key
  have hsub (i : S) : (D i).chart '' closedBall 0 1 ⊆ U i := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [hD i z hz']
    exact (hball (hmem i hz') i).2.2.1
  refine ⟨D, hD, fun i z hz => ?_, fun i z hz w hw he => ?_, fun i => ?_,
    fun i j hij => Disjoint.mono (hsub i) (hsub j) (hd i.2 j.2 (Subtype.coe_ne_coe.mpr hij))⟩
  · have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    rw [hD i z hz']
    exact (hball (hmem i hz') i).2.1
  · have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    rw [hD i z hz', hD i w hw'] at he
    exact (smul_right_inj (hu i)).mp
      (hinj i (hball (hmem i hz') i).2.2.2 (hball (hmem i hw') i).2.2.2 he)
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have he : (fun w => b i (u i • w)) =ᶠ[𝓝 z] (D i).chart := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact (hD i w (mem_ball_zero_iff.mp hw).le).symm
    rw [← ((hiso i (mem_ball_zero_iff.mp hz).le).congr he).map_nhds_eq]
    exact Filter.image_mem_map (isOpen_ball.mem_nhds hz)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
