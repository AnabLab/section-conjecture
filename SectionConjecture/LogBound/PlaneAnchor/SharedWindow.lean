import SectionConjecture.LogBound.PlaneAnchor.ChartPeriods
import SectionConjecture.LogBound.PlaneAnchor.CutRims
import SectionConjecture.LogBound.PlaneAnchor.SeamWindows

/-!
# Common cuts and readings for the moving and reference plane pencils

First choose the two open chart domains and a cut bound for every edge.
The compact neighbourhoods may shrink after the cuts are chosen. Neither
depends on the logarithms used to compare the readings on the face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G E J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {a : E → S → ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- The large windows used to choose the cuts, including the two inverse
tests for the exterior atlas at any point of each closed patch. -/
structure Chart.SeamWindow (F : Pencil S G) (C : E → Chart S G) (p : S) (g : G) where
  radius : ℝ
  U : Set (S × G × ℂ)
  isOpen : IsOpen U
  centre : (p, g, (0 : ℂ)) ∈ U
  windows : Chart.LargeWindows C F U radius
  directions : ∀ e y, y ∈ U → ∀ x ∈ (C e).patch F y (radius : ℂ) (radius : ℂ),
    (C e).Directions F (y, x) ∧ (C e).swap.Directions F (y, x)

variable [Finite E] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]

/-- After fixing the cuts, take a compact neighbourhood on which every
smoothing parameter lies strictly inside its two cuts. -/
theorem Chart.SeamWindow.cuts {C : E → Chart S G} {g : G} (W : Chart.SeamWindow F C p g)
    {r : ℝ} (hr : r < W.radius) {u v : E → ℂ}
    (hu : ∀ e, u e ≠ 0) (hv : ∀ e, v e ≠ 0)
    (bu : ∀ e, ‖u e‖ < r) (bv : ∀ e, ‖v e‖ < r) :
    ∃ K ∈ 𝓝 (p, g, (0 : ℂ)), Chart.Cuts F C W.U K W.radius u v :=
  Chart.Cuts.choose W.windows (W.isOpen.mem_nhds W.centre) hu hv
    (fun e => (bu e).trans hr) (fun e => (bv e).trans hr)

/-- Both pencils use the same ordered cuts and initial logarithm at each
edge. The logarithms, finite parts and slopes agree on one face germ for
all edges and all numerators. -/
theorem Charts.shared_window [Fintype J] (A : ∀ e, Charts F p (a e))
    (hi : Function.Injective fun e => a e p) (g : G)
    (hb : ∀ e k j, AnalyticAt ℂ (B j) ((p, k, 0), a e p))
    (he : ∀ e j, ∀ᶠ t in 𝓝 ((p, g), a e p),
      B j ((t.1.1, t.1.2, 0), t.2) = B j ((t.1.1, 0, 0), t.2)) :
    ∃ (r : ℝ) (W : Chart.SeamWindow F (fun e => (A e).chart g) p g)
      (W₀ : Chart.SeamWindow F (fun e => (A e).chart 0) p 0),
      0 < r ∧ r < W.radius ∧ r < W₀.radius ∧
      ∀ u v : E → ℂ, (∀ e, u e ≠ 0) → (∀ e, v e ≠ 0) →
        (∀ e, ‖u e‖ < r) → (∀ e, ‖v e‖ < r) →
        ∃ K ∈ 𝓝 (p, g, (0 : ℂ)), ∃ K₀ ∈ 𝓝 (p, (0 : G), (0 : ℂ)),
          Chart.Cuts F (fun e => (A e).chart g) W.U K W.radius u v ∧
          Chart.Cuts F (fun e => (A e).chart 0) W₀.U K₀ W₀.radius u v ∧
          ∀ c : E → ℂ, (∀ e, Complex.exp (c e) = -F.first (p, a e p) / (u e * v e)) →
            ∃ (R : ∀ e, Reading ((A e).chart g) p g B (u e) (v e) (c e))
              (R₀ : ∀ e, Reading ((A e).chart 0) p 0 B (u e) (v e) (c e)),
              ∀ᶠ t in 𝓝 (p, g), ∀ e, (R e).log (t.1, t.2, 0) = (R₀ e).log (t.1, 0, 0) ∧
                ∀ j, (R e).finitePart j (t.1, t.2, 0) = (R₀ e).finitePart j (t.1, 0, 0) ∧
                  (R e).slope j (t.1, t.2, 0) = (R₀ e).slope j (t.1, 0, 0) := by
  have windows (k : G) : Nonempty (Chart.SeamWindow F (fun e => (A e).chart k) p k) := by
    obtain ⟨s, U, ho, hp, H, hd⟩ :=
      Chart.seam_windows (A := fun e => (A e).chart k) (a := a) (fun e => (A e).valid k) hi
    exact ⟨⟨s, U, ho, hp, H, hd⟩⟩
  obtain ⟨W⟩ := windows g
  obtain ⟨W₀⟩ := windows 0
  choose ρ hρ pair using fun e => (A e).periods (B := B) g (hb e) (he e)
  have small : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e, r < ρ e :=
    eventually_all.mpr fun e => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hρ e))
  have inside : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < min W.radius W₀.radius :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min W.windows.pos W₀.windows.pos))
  have pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, bound, hs⟩ := (pos.and (inside.and small)).exists
  obtain ⟨h₁, h₀⟩ := lt_min_iff.mp bound
  refine ⟨r, W, W₀, hr, h₁, h₀, ?_⟩
  intro u v hu hv bu bv
  obtain ⟨K, hK, H⟩ := W.cuts h₁ hu hv bu bv
  obtain ⟨K₀, hK₀, H₀⟩ := W₀.cuts h₀ hu hv bu bv
  refine ⟨K, hK, K₀, hK₀, H, H₀, ?_⟩
  intro c hc
  choose R R₀ agree using fun e => pair e (u e) (v e)
    ((bu e).trans (hs e)) ((bv e).trans (hs e)) (c e) (hc e)
  exact ⟨R, R₀, eventually_all.mpr agree⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
