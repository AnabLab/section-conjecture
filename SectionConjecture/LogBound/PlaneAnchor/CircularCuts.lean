import SectionConjecture.LogBound.PlaneAnchor.BranchDisks
import SectionConjecture.LogBound.PlaneAnchor.ExteriorRims
import SectionConjecture.LogBound.PlaneAnchor.TreeLink

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree

open Set Metric Topology OAI.NumberTheory.Transcendence.Analytic
open scoped unitInterval

/-- Simultaneous circular cuts on the joining line, in the scalar parameters of
the normalized branches. The exterior contains all the bounding circles. -/
theorem joining_rims {J : Type} [TopologicalSpace J] [T2Space J] [Plots J]
    {S : Set J} [Finite S] (b : S → ℂ → J)
    (center : ∀ i : S, b i 0 = i.val) (germ : ∀ i, HolIsoAt (fun z : Cn 1 => b i (z 0)) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      let O := (⋃ i : S, b i '' ball (0 : ℂ) r)ᶜ
      IsClosed O ∧ O ⊆ Sᶜ ∧
        ∃ (D : ∀ i : S, Disk i) (A : ∀ i, Rim (D i) O),
          (∀ x : (Sᶜ : Set J), x.val ∈ O ∨ ∃ i, x ∈ (A i).patch) ∧
          (∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch) ∧
          ∀ (i : S) (t : I), ((A i).boundary t).val =
            b i (r * (Circle.exp (2 * Real.pi * (t : ℝ)) : ℂ)) := by
  obtain ⟨r₀, hr₀, hdisk⟩ := branch_disks (fun i (z : Cn 1) => b i (z 0)) center germ
    (fun _ => univ) (fun _ => Filter.univ_mem)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  intro O
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  obtain ⟨D, hD, -, hinj, hop, hdisj⟩ :=
    hdisk (fun _ => (r : ℂ)) (fun _ => hr0) (fun _ => hnr.trans_le hr.2.le)
  have hD' (i : S) (z : Cn 1) (hz : ‖z‖ ≤ 1) : (D i).chart z = b i (r * z 0) := by
    rw [hD i z hz]
    rfl
  have himg (i : S) : (D i).chart '' ball 0 1 = b i '' ball (0 : ℂ) r := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      refine ⟨r * z 0, ?_, (hD' i z hz'.le).symm⟩
      rw [mem_ball_zero_iff, norm_mul, hnr]
      exact mul_lt_of_lt_one_right hr.1 ((norm_le_pi_norm z 0).trans_lt hz')
    · rintro ⟨w, hw, rfl⟩
      have hw' : ‖fun _ : Fin 1 => w / r‖ < 1 := by
        rw [pi_norm_const, norm_div, hnr, div_lt_one hr.1]
        exact mem_ball_zero_iff.mp hw
      refine ⟨fun _ => w / r, mem_ball_zero_iff.mpr hw', ?_⟩
      rw [hD' i _ hw'.le]
      congr 1
      field_simp
  have hOc : IsClosed O :=
    (isOpen_iUnion fun i => himg i ▸ hop i).isClosed_compl
  have hOS : O ⊆ Sᶜ := by
    intro x hx hxS
    exact hx (mem_iUnion.mpr ⟨⟨x, hxS⟩, 0, mem_ball_self hr.1, center _⟩)
  have hcut : O = Sᶜ \ ⋃ i, (D i).chart '' ball 0 1 := by
    rw [iUnion_congr himg]
    ext x
    exact ⟨fun hx => ⟨hOS hx, hx⟩, fun hx => hx.2⟩
  obtain ⟨-, houter, P, z, hPc, hcov, hPd, hnz, hz, hseam⟩ :=
    exterior_rims (T := Sᶜ) (K := O) (fun i => (D i).chart) hinj hop hdisj
      (fun i h => h (by rw [(D i).center]; exact i.2))
      (fun i y hy => (D i).away (x := y) fun h0 => by
        rw [mem_singleton_iff.mp h0, norm_zero] at hy
        exact zero_ne_one hy)
      hcut
  refine ⟨hOc, hOS, D,
    fun i => ⟨P i, hPc i, z i, hnz i, houter i, fun x hx => ⟨hseam i x hx, hz i x⟩⟩,
    hcov, hPd, fun i t => ?_⟩
  change (D i).chart (positive t).val = _
  rw [hD' i _ (norm_positive t).le, positive_apply]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Tree
