import SectionConjecture.LogBound.PlaneAnchor.NeckBlocks
import SectionConjecture.LogBound.PlaneAnchor.RimEndpoints

/-!
# Common logarithms and terminal sections for all labelled crossings

For trperiod, Lemma `lem:gen`, C2.12–15. The marked branches determine
the cuts after the analytic windows have been fixed. Keep the tree edge
in the same finite family. Both charts then use one first-variation
logarithm at each node and the same two sections on the central face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {S G E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {a : Option E → S → ℂ × ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {F : Pencil S G} {A : ∀ i, Charts F p (a i)}
    {W : Chart.SeamWindow F (fun i => (A i).chart g) p g}
    {W₀ : Chart.SeamWindow F (fun i => (A i).chart 0) p 0}
    {r : ℝ} {u v : Option E → ℂ}

/-- The sign and orientation of the lower and upper seams are fixed before
using the exterior product. -/
structure MatchedCuts (A : ∀ i, Charts F p (a i))
    (N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ)
    (W : Chart.SeamWindow F (fun i => (A i).chart g) p g)
    (W₀ : Chart.SeamWindow F (fun i => (A i).chart 0) p 0)
    (r : ℝ) (u v : Option E → ℂ) where
  c : Option E → ℂ
  scale : ∀ i, Complex.exp (c i) = -F.first (p, a i p) / (u i * v i)
  left : CutReading F (fun i => (A i).chart g) p g N W r u v c
  right : CutReading F (fun i => (A i).chart 0) p 0 N W₀ r u v c
  agree : ∀ i j, (left.read i).finitePart j (p, g, 0) = (right.read i).finitePart j (p, 0, 0) ∧
    (left.read i).slope j (p, g, 0) = (right.read i).slope j (p, 0, 0)
  lo : Option E → Arc.Endpoint F p g
  hi : Option E → Arc.Endpoint F p g
  lower : ∀ i, (lo i).moving = (fun y => ((A i).chart g).lower y (u i) 1)
  lower₀ : ∀ i, (lo i).reference = (fun y => ((A i).chart 0).lower y (u i) 1)
  upper : ∀ i, (hi i).moving = (fun y => ((A i).chart g).upper y (v i) 1)
  upper₀ : ∀ i, (hi i).reference = (fun y => ((A i).chart 0).upper y (v i) 1)

/-- In particular all crossings can use the very same reference blocks. -/
def MatchedCuts.blocks (D : MatchedCuts A N W W₀ r u v) :
    NeckBlocks (fun i => (A i).chart g) (fun i => (A i).chart 0) p g N u v D.c :=
  ⟨D.left.read, D.right.read, D.agree⟩

/-- Choose the analytic windows before shrinking the cuts to fit the
normalization and the finite list of component loops. -/
theorem matched_cuts [Fintype E] [Fintype B] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (A : ∀ i, Charts F p (a i)) (hf : ∀ i, F.Nodal p (a i))
    (inj : Function.Injective fun i => a i p) (g : G)
    (hol : ∀ j k z, AnalyticAt ℂ (N j) ((p, k, 0), z))
    (face : ∀ j y k z, N j ((y, k, 0), z) = N j ((y, 0, 0), z)) :
    ∃ r : ℝ, 0 < r ∧
      ∃ (W : Chart.SeamWindow F (fun i => (A i).chart g) p g)
        (W₀ : Chart.SeamWindow F (fun i => (A i).chart 0) p 0),
        r < W.radius ∧ r < W₀.radius ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ u v : Option E → ℂ,
          (∀ i, u i ≠ 0) → (∀ i, v i ≠ 0) →
          (∀ i, ‖u i‖ < δ) → (∀ i, ‖v i‖ < δ) →
          Nonempty (MatchedCuts A N W W₀ r u v) := by
  obtain ⟨r, hr, V, V₀, _, _, m, n, -, cut⟩ := Charts.paired_readings (B := N) A hf inj g
    (fun _ k j => hol j k _) (fun _ j => Eventually.of_forall fun t => face j _ _ _)
  choose ρ hρ ends using fun i => (A i).rim_endpoints g
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ < ρ i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hρ i))
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have lt : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
  obtain ⟨δ, hd, hd', small⟩ := (pos.and (lt.and h)).exists
  refine ⟨r, hr, V, V₀, m, n, δ, hd, hd', ?_⟩
  intro u v hu hv lu lv
  obtain ⟨c, hc, L, L₀, same, -⟩ := cut u v hu hv
    (fun i => (lu i).trans hd') (fun i => (lv i).trans hd')
  choose lo _ low using fun i => ends i (u i) (hu i) ((lu i).trans (small i))
  choose _ hi high using fun i => ends i (v i) (hv i) ((lv i).trans (small i))
  exact ⟨c, hc, L, L₀, fun i => (same.self_of_nhds i).2, lo, hi,
    fun i => (low i).1, fun i => (low i).2.1,
    fun i => (high i).2.2.1, fun i => (high i).2.2.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
