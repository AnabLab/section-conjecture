import SectionConjecture.LogBound.TraceCharts.MarkWindow

/-!
# Window bounds on every fibre of the marked cover

Part of (H15) of #2120. The windows of the cover `GraphData.coverOn` are read from the values
at the joint markings (`GraphData.onMarkings`). A point of the cover over the base point of `z`
is read at `z` itself from a marking over `z` (`GraphData.covers`), so bounds at all markings
above the points of `S` hold at every point of the cover over the image of `S`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.GraphData

open Topology Trace InternalSheets Pivot

/-- Bounds on all markings above the given domain hold on every fibre
of the marked cover. The fallback is arbitrary away from the graph. -/
theorem bounds_onMarkings {α X : Type} [Fintype X] [DecidableEq X]
    {B : Scored.Bank X} {t : ℝ} {A C : Branch α}
    {g n : ℕ} [NeZero n] {Λ : Trace.Basis g} {S : Set (Space g)}
    (G : GraphData g Λ S n)
    (values : (G.D →+* ℂ) → Fin G.w → Stack.Window B t A C)
    (fallback : Fin G.w → Stack.Window B t A C) (hS : IsOpen S)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ V ∈ 𝓝 p,
      Regular (fun p => G.onMarkings values fallback p i)
        (G.graph ∩ S ×ˢ Set.univ ∩ V))
    {Γ ω σ : ℝ}
    (hb : ∀ z ∈ S, ∀ δ : G.D →+* ℂ,
      (∀ r, δ (algebraMap G.R G.D r) = G.ρ z r) →
      ∀ i, Bounds (values δ i) Γ ω σ) :
    let F := G.coverOn hS (G.periodic_onMarkings values fallback) hreg
    ∀ z ∈ S, ∀ y, F.π y = TraceRows.project Λ z → Bounds (F.W y) Γ ω σ := by
  intro F z hz y hy
  have : Nonempty G.Point := ⟨y⟩
  obtain ⟨⟨a, i⟩, h, -⟩ := G.covers z y hy
  dsimp only at h
  have ha : (z, G.coords a) ∈ G.graph := ⟨a, rfl⟩
  rw [G.read_of_mem i ha] at h
  change Bounds (G.window (G.onMarkings values fallback) y) Γ ω σ
  rw [← h, G.window_mk (G.periodic_onMarkings values fallback) i _ ha, G.onMarkings_coords]
  exact hb z hz a.toRingHom a.commutes i

end SectionConjecture.LogBound.TraceCharts.GraphData
