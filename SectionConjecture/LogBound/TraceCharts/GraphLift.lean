import SectionConjecture.LogBound.TraceCharts.GraphCover
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# The markings of the graph cover as holomorphic local lifts

Part (I4c) of #2120. On the graph of a presentation `GraphData` over `S`, the marking at a point
of the graph is the solution with the given coordinates (`GraphData.value`). Near each point of
the graph over `S` it is a holomorphic local family of points of `D` over `ρ`, read at the base
point of the graph point (`GraphData.exists_lift`): the local lift through the marking
(`EtaleLift.exists_lift`) is unique among continuous families, and the marking is continuous on
the graph (`GraphData.differentiableOn_value`). The evaluation `ρ` must be analytic on `S`, as the
evaluation of `MarkingCover` is (`Evaluation.holo`).

So a window on the graph that is, near each point of the graph, a window of the base point alone,
regular there, is regular on the graph as `GraphData.patchOn` asks (`regularOn_of_local`). The
continued markings of the leaves are of this kind: functions of the local lift of the marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Filter Topology Trace TraceRows
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} {n : ℕ}

namespace GraphData

variable (G : GraphData g Λ S n)

/-- The marking at a point of the graph, as a ring homomorphism. -/
def marking {p : Space g × (Fin G.m → ℂ)} (hp : p ∈ G.graph) : G.D →+* ℂ :=
  hp.choose.toRingHom

theorem marking_apply {p : Space g × (Fin G.m → ℂ)} (hp : p ∈ G.graph) (d : G.D) :
    G.marking hp d = G.value d p := by
  rw [G.value_eq hp.choose hp.choose_spec d]
  rfl

theorem marking_algebraMap {p : Space g × (Fin G.m → ℂ)} (hp : p ∈ G.graph) (r : G.R) :
    G.marking hp (algebraMap G.R G.D r) = G.ρ p.1 r :=
  hp.choose.commutes r

/-- **The marking is a holomorphic local lift.** Let `ρ` be analytic on the open `S`. Through a
marking `q₀` over a point `z₀` of `S` there is a holomorphic local family `Q` of points of `D`
over `ρ`, and at the points of the graph over `S` near `(z₀, coords q₀)` the marking is `Q` at
the base point. -/
theorem exists_lift (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤) (hS : IsOpen S)
    (hρ : ∀ r, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z r) z) {z₀ : Space g} (hz₀ : z₀ ∈ S)
    (q₀ : Sol (G.ρ z₀) G.D) :
    ∃ Q : Space g → G.D →+* ℂ, Q z₀ = q₀.toRingHom ∧
      (∀ᶠ z in 𝓝 z₀, (∀ r, Q z (algebraMap G.R G.D r) = G.ρ z r) ∧
        ∀ d, AnalyticAt ℂ (fun z => Q z d) z) ∧
      ∀ᶠ p in 𝓝[G.graph ∩ S ×ˢ Set.univ] (z₀, G.coords q₀), ∀ d, G.value d p = Q p.1 d := by
  have hp : ∀ᶠ z in 𝓝 z₀, ∀ r, AnalyticAt ℂ (fun z => G.ρ z r) z :=
    Filter.mem_of_superset (hS.mem_nhds hz₀) fun z hz r => hρ r z hz
  obtain ⟨Q, hQ0, hQev, huniq⟩ :=
    EtaleLift.exists_lift (P := G.R) (T := G.D) hp q₀.toRingHom fun r => q₀.commutes r
  refine ⟨Q, hQ0, hQev, ?_⟩
  set s := G.graph ∩ S ×ˢ (Set.univ : Set (Fin G.m → ℂ))
  have h₀ : (z₀, G.coords q₀) ∈ s := ⟨⟨q₀, rfl⟩, hz₀, Set.mem_univ _⟩
  let v : s → G.D →+* ℂ := fun y => G.marking y.2.1
  have hv : ∀ d, ContinuousAt (fun y => v y d) ⟨_, h₀⟩ := by
    intro d
    have hc := continuousOn_iff_continuous_domRestrict.mp
      (G.differentiableOn_value hgen d).continuousOn
    refine (hc.continuousAt (x := ⟨_, h₀⟩)).congr (Eventually.of_forall fun y => ?_)
    exact (G.marking_apply y.2.1 d).symm
  have hv₀ : v ⟨_, h₀⟩ = q₀.toRingHom := by
    ext d
    change G.marking h₀.1 d = q₀ d
    rw [G.marking_apply, G.value_eq q₀ rfl d]
  have h := huniq (fun y : s => y.1.1) v ⟨_, h₀⟩
    (continuous_fst.comp continuous_subtype_val).continuousAt rfl hv hv₀
    (Eventually.of_forall fun y r => G.marking_algebraMap y.2.1 r)
  rw [nhds_subtype, Filter.eventually_comap] at h
  filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with p hp' hps d
  rw [← G.marking_apply hps.1 d]
  exact RingHom.congr_fun (hp' ⟨p, hps⟩ rfl) d

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}

/-- **Windows of the base point are regular on the graph.** If near each point of the graph over
`S` the window is a window `Ψ` of the base point alone, regular near the base point, then it is
regular near each point of the graph over `S`, as `GraphData.patchOn` asks. -/
theorem regularOn_of_local {Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C}
    (h : ∀ p₀ ∈ G.graph ∩ S ×ˢ Set.univ, ∃ Ψ : Space g → Fin G.w → Window B t A C,
      ∃ U ∈ 𝓝 p₀.1, (∀ i, Regular (fun z => Ψ z i) U) ∧
        ∀ᶠ p in 𝓝[G.graph ∩ S ×ˢ Set.univ] p₀, Wc p = Ψ p.1) :
    ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N) := by
  intro i p₀ hp₀
  obtain ⟨Ψ, U, hU, hreg, heq⟩ := h p₀ hp₀
  obtain ⟨N₁, hN₁, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heq
  have hfst : Prod.fst ⁻¹' U ∈ 𝓝 p₀ := continuous_fst.continuousAt.preimage_mem_nhds hU
  refine ⟨N₁ ∩ Prod.fst ⁻¹' U, Filter.inter_mem hN₁ hfst, ?_⟩
  have hmaps : Set.MapsTo Prod.fst (G.graph ∩ S ×ˢ Set.univ ∩ (N₁ ∩ Prod.fst ⁻¹' U)) U :=
    fun p hp => hp.2.2
  have hΨ : Regular (fun p : Space g × (Fin G.m → ℂ) => Ψ p.1 i)
      (G.graph ∩ S ×ˢ Set.univ ∩ (N₁ ∩ Prod.fst ⁻¹' U)) :=
    ⟨fun l a b => ((hreg i).gates l a b).comp differentiableOn_fst hmaps,
      fun c a b => ((hreg i).proj c a b).comp differentiableOn_fst hmaps,
      fun p hp p' hp' => (hreg i).floor _ (hmaps hp) _ (hmaps hp')⟩
  refine regular_congr hΨ fun p hp => ?_
  have e : Wc p = Ψ p.1 := hsub ⟨hp.2.1, hp.1⟩
  rw [e]

end GraphData

end

end SectionConjecture.LogBound.TraceCharts
