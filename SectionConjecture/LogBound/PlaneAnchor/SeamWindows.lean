import SectionConjecture.LogBound.PlaneAnchor.LargeWindows
import SectionConjecture.LogBound.PlaneAnchor.SeamInverse
import SectionConjecture.LogBound.PlaneAnchor.SwapChart

/-!
# Both seam coordinates on a common family of windows

The same closed windows carry inverse germs for either choice of axis.
The marked coordinate need only be nonzero at the point where its
inverse is used. All nonzero choices of scale are allowed there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {g : G}

/-- Use the normalized first axis and the original plane equation as
coordinates. In the exchanged chart this tests the second axis. -/
def Directions (C : Chart S G) (F : Pencil S G) (z : (S × G × ℂ) × ℂ × ℂ) : Prop :=
  (C.uv z).1 ≠ 0 → ∀ u : ℂ, u ≠ 0 →
    let dir := fun t => (C.uv t).1 / u
    let L := fun t => (dir t, F.equation t)
    AnalyticAt ℂ dir z ∧
    ∃ q : (S × G × ℂ) × ℂ × ℂ → ℂ × ℂ, AnalyticAt ℂ q (z.1, L z) ∧
      (∀ᶠ t in 𝓝 z, q (t.1, L t) = t.2) ∧
      ∀ᶠ v in 𝓝 (z.1, L z), L (v.1, q v) = v.2

/-- Both tests hold throughout a neighbourhood of the labelled node. -/
theorem At.directions {C : Chart S G} {a : S → ℂ × ℂ} (h : C.At F p a g) :
    ∀ᶠ z in 𝓝 ((p, g, (0 : ℂ)), a p), C.Directions F z ∧ C.swap.Directions F z :=
  h.seam_inverse.and h.swap.seam_inverse

/-- The radius and parameter neighbourhood precede the choice of cuts and
of the branch used at each point of the closed patch. -/
theorem seam_windows {E : Type} [Finite E] {A : E → Chart S G} {a : E → S → ℂ × ℂ}
    (h : ∀ e, (A e).At F p (a e) g) (hi : Function.Injective fun e => a e p) :
    ∃ (r : ℝ) (U : Set (S × G × ℂ)), IsOpen U ∧ (p, g, (0 : ℂ)) ∈ U ∧
      LargeWindows A F U r ∧ ∀ e y, y ∈ U → ∀ x ∈ (A e).patch F y (r : ℂ) (r : ℂ),
        (A e).Directions F (y, x) ∧ (A e).swap.Directions F (y, x) := by
  obtain ⟨r, U, ho, h₀, W, H⟩ := large_windows h hi
    (P := fun e z => (A e).Directions F z ∧ (A e).swap.Directions F z)
    (Q := fun _ _ => True) (fun e => (h e).directions)
    (fun _ => Eventually.of_forall fun _ => trivial)
  refine ⟨r, U, ho, h₀, W, ?_⟩
  intro e y hy x hx
  obtain ⟨_, he, h₁, h₂⟩ := hx
  have hr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg W.pos.le]
  rw [hr] at h₁ h₂
  have hz : ‖(A e).uv (y, x)‖ ≤ r := by
    rw [Prod.norm_def]
    exact max_le h₁ h₂
  have hd := (H e y hy _ hz).1.self_of_nhds
  rw [he] at hd
  exact hd

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
