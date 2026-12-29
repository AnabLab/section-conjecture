import SectionConjecture.LogBound.PlaneAnchor.CutFibre
import SectionConjecture.LogBound.PlaneAnchor.CylinderLabels

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Metric

/-- On the central fibre the discarded strict patch consists precisely
of the two open branch disks, including their common centre. -/
theorem Window.strict_axes {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {A : Chart S G} {F : Pencil S G}
    {p : S} {g : G} {r u : ℝ} (W : A.Window F (p, g, 0) r)
    (hu : 0 < u) (small : u ≤ r) (z : F.fibre (p, g, 0)) :
    z ∈ A.strictPatch F (p, g, 0) u u ↔
      ∃ w ∈ ball (0 : ℂ) u, z.val = A.xy ((p, g, 0), w, 0) ∨
        z.val = A.xy ((p, g, 0), 0, w) := by
  have hn : ‖(u : ℂ)‖ = u := Complex.norm_of_nonneg hu.le
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    have h := W.patch_product (hn.trans_le small) (hn.trans_le small) hx
    rw [zero_mul, mul_eq_zero] at h
    rw [hn] at h₁ h₂
    rcases h with h | h
    · exact ⟨_, mem_ball_zero_iff.mpr h₂, Or.inr (hx.2.1.symm.trans
        (congrArg (fun q => A.xy ((p, g, 0), q)) (Prod.ext h rfl)))⟩
    · exact ⟨_, mem_ball_zero_iff.mpr h₁, Or.inl (hx.2.1.symm.trans
        (congrArg (fun q => A.xy ((p, g, 0), q)) (Prod.ext rfl h)))⟩
  · rintro ⟨w, hw, h⟩
    have hw' : ‖w‖ < ‖(u : ℂ)‖ := (mem_ball_zero_iff.mp hw).trans_eq hn.symm
    have h0 : ‖(0 : ℂ)‖ < ‖(u : ℂ)‖ := norm_zero.trans_lt (hu.trans_eq hn.symm)
    obtain ⟨c, hc, h₁, h₂⟩ : ∃ c : ℂ × ℂ, z.val = A.xy ((p, g, 0), c) ∧
        ‖c.1‖ < ‖(u : ℂ)‖ ∧ ‖c.2‖ < ‖(u : ℂ)‖ :=
      h.elim (fun h => ⟨_, h, hw', h0⟩) (fun h => ⟨_, h, h0, hw'⟩)
    have hr : A.uv ((p, g, 0), z.val) = c := by
      rw [hc]
      refine W.right c ((Prod.norm_def c).trans_le (max_le ?_ ?_))
      · exact (h₁.le.trans_eq hn).trans small
      · exact (h₂.le.trans_eq hn).trans small
    refine ⟨⟨z.property, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> rw [hr]
    · exact hc.symm
    · exact h₁.le
    · exact h₂.le
    · exact h₁
    · exact h₂

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
