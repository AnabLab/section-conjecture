import SectionConjecture.LogBound.TraceCharts.Assigned
import SectionConjecture.LogBound.TraceCharts.RoomJoint

/-!
# Periodic windows through the joint sheet

Trmean 190–255. Evaluate the whole list of windows on one joint
marking at a time. This retains the correlations between repeated
vertices and between windows at the same marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.GraphData

noncomputable section

open Filter Topology Trace TraceRows InternalSheets
open OAI.NumberTheory.Transcendence Tensor Schanuel Schanuel.Presentation Scored Stack Pivot
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}
  {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)
  (Ψ : (G.D →+* ℂ) → Fin G.w → Window B t A C) (fallback : Fin G.w → Window B t A C)

/-- Read the list at the joint marking over the point of the graph. -/
def onMarkings (p : Space g × (Fin G.m → ℂ)) : Fin G.w → Window B t A C :=
  if hp : p ∈ G.graph then Ψ (G.marking hp) else fallback

theorem onMarkings_eq {p : Space g × (Fin G.m → ℂ)} (hp : p ∈ G.graph) :
    G.onMarkings Ψ fallback p = Ψ (G.marking hp) := dite_eq_left hp

theorem onMarkings_coords {z : Space g} (a : Sol (G.ρ z) G.D) :
    G.onMarkings Ψ fallback (z, G.coords a) = Ψ a.toRingHom := by
  rw [G.onMarkings_eq Ψ fallback (show (z, G.coords a) ∈ G.graph from ⟨a, rfl⟩)]
  congr 1
  ext d
  rw [G.marking_apply, G.value_eq a rfl]
  rfl

theorem periodic_onMarkings : G.Periodic (G.onMarkings Ψ fallback) := by
  intro k p hp i
  rw [G.onMarkings_eq Ψ fallback ((G.mem_graph_add k).mpr hp),
    G.onMarkings_eq Ψ fallback hp]
  have h : G.marking ((G.mem_graph_add k).mpr hp) = G.marking hp := by
    ext d
    rw [G.marking_apply, G.marking_apply, G.value_add_period]
  rw [h]

/-- Test regularity on a local holomorphic lift to the joint algebra.
All windows of the lift use the same base neighbourhood. -/
theorem regular_onMarkings
    (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤) (hS : IsOpen S)
    (hρ : ∀ r, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z r) z)
    (hΨ : ∀ x ∈ S, ∀ Q : Space g → G.D →+* ℂ,
      (∀ᶠ z in 𝓝 x, (∀ r, Q z (algebraMap G.R G.D r) = G.ρ z r) ∧
        ∀ d, AnalyticAt ℂ (fun w => Q w d) z) →
      ∃ U ∈ 𝓝 x, ∀ i, Regular (fun z => Ψ (Q z) i) U) :
    ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => G.onMarkings Ψ fallback p i) (G.graph ∩ S ×ˢ Set.univ ∩ N) := by
  apply G.regularOn_of_local
  intro p hp
  obtain ⟨Q, -, hQ, he⟩ := G.exists_marking_lift hgen hS hρ hp
  obtain ⟨U, hu, hr⟩ := hΨ p.1 hp.2.1 Q hQ
  refine ⟨fun z => Ψ (Q z), U, hu, hr, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with p' he' hp'
  rw [G.onMarkings_eq Ψ fallback hp'.1, he' hp'.1]

end

end SectionConjecture.LogBound.TraceCharts.GraphData
