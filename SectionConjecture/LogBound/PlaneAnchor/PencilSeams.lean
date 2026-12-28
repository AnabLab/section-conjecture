import SectionConjecture.LogBound.PlaneAnchor.RimChart
import SectionConjecture.LogBound.PlaneAnchor.CutLabels

/-!
# The exterior and its two labelled seams on the central fibre
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts

open Smoothing.Exterior Set Filter Topology

variable {S G E X : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [Finite E] [TopologicalSpace X] [T2Space X]
    {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}

/-- Read all the seams on the same exterior, at any point of the time-zero face. -/
theorem pencil_seams (H : Cuts F A U K r u v) (hj : IsOpenEmbedding j)
    (base : ∀ t, π (j t) = t.val.1) (hp : Continuous π) (hc : IsCompact (π ⁻¹' K))
    {b : S × G × ℂ} (hb : b.2.2 = 0) (hK : K ∈ 𝓝 b) :
    let D := H.exterior π j
    IsCompact D ∧ IsProperMap (fun x : D => π x.val) ∧
    (∀ i z, H.rim j i b z ∈ D ∧ π (H.rim j i b z) = b) ∧
    ∀ x ∈ D, π x = b →
      (∀ᶠ y in 𝓝 x, y ∈ D ∧ ∀ i z, y ≠ H.rim j i (π y) z) ∨
      ∃ i : E × Bool, x ∈ (A i.1).region j r ∧ ‖axis A j u v i x‖ = 1 ∧
        ∀ᶠ y in 𝓝 x, y ∈ (A i.1).region j r ∧
          (y ∈ D ↔ 1 ≤ ‖axis A j u v i y‖) ∧
          ∀ l z, y = H.rim j l (π y) z ↔ l = i ∧ axis A j u v i y = phase i.2 z := by
  have W := H.windows
  obtain ⟨h1, h2, h3, h4⟩ := @cut_labels X (S × G × ℂ) E Circle _ _ _ _ ⟨b⟩ _ π hp K hK hc
    (fun e => (A e).region j r) (fun e => (A e).coordinates j (u e) (v e))
    (fun e y => y.2.2 * (A e).h y / (u e * v e))
    (fun e => open_region hj (W.germs e) W.pos)
    (fun e => continuous_coordinates hj (W.germs e) W.pos (u e) (v e))
    (fun e => by show b.2.2 * _ / _ = 0; rw [hb, zero_mul, zero_div])
    (fun e x hx => coordinates_product hj base (W.window e) W.pos (u e) (v e) x hx)
    (fun e => region_compact hj.injective base (H.left e) (H.right e) (H.below e)
      (H.above e) H.compact H.sub ((W.continuousOn e).mono H.sub)
      fun y hy => W.window e y (H.sub hy))
    (fun e => (coordinates_inj hj base (H.left e) (H.right e) r (A e)).mono
      fun _ hx => hx.2.1)
    (fun e k hek => region_disjoint hj.injective base (H.left e) (H.right e) (H.below e)
      (H.above e) (H.left k) (H.right k) (H.below k) (H.above k)
      fun y hy => W.cut_apart H.below H.above (H.sub hy) e k hek)
    (H.rim j) (fun i => phase i.2) (fun i a => phase_norm i.2 a)
    (fun i y hy a => by
      obtain ⟨e1, e2, e3, e4⟩ := H.rim_spec j hj.injective base i hy a
      exact ⟨e1, ⟨by rw [e1]; exact hy, e2, e3⟩, e4⟩)
  exact ⟨h1, h2, fun i a => h3 i b (mem_of_mem_nhds hK) a, h4⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts
