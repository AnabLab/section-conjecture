import SectionConjecture.LogBound.TraceCharts.GraphCover

/-!
# Windows on the graph cover from finitely many marking values

Part of (I4) of #2120: the window `Wc` of the `EtalePatch` family.

* `regular_comp`, `regular_mono`: regular window data pull back along
  holomorphic maps and restrict to smaller sets.
* `GraphData.value_add_period`: the value of an element of `D` at a
  marking does not see a period translation downstairs.
* `GraphData.valueWindow`: a window that depends on the lift only
  through finitely many values `GraphData.value (d l)`. It is
  periodic (`periodic_valueWindow`), and it is regular on the graph
  over `S` as soon as it is regular in the values
  (`regular_valueWindow`, by `differentiableOn_value`).
* `GraphData.patchOn`, `GraphData.coverOn`: the patches and the cover
  of #2835 with the chart `T` cut down to the graph over `S`, so that
  regularity is needed only there.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Filter Topology Trace TraceRows
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}

/-- Regular window data pull back along holomorphic maps. -/
theorem regular_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {W : E → Window B t A C} {V : Set E}
    (h : Regular W V) {f : E' → E} {V' : Set E'} (hf : DifferentiableOn ℂ f V')
    (hm : Set.MapsTo f V' V) : Regular (W ∘ f) V' where
  gates l a b := (h.gates l a b).comp hf hm
  proj b a c := (h.proj b a c).comp hf hm
  floor _ hz _ hz' := h.floor _ (hm hz) _ (hm hz')

/-- Regular window data stay regular on smaller sets. -/
theorem regular_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → Window B t A C} {V V' : Set E} (h : Regular W V) (hV : V' ⊆ V) : Regular W V' where
  gates l a b := (h.gates l a b).mono hV
  proj b a c := (h.proj b a c).mono hV
  floor _ hz _ hz' := h.floor _ (hV hz) _ (hV hz')

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} {n : ℕ}

namespace GraphData

variable (G : GraphData g Λ S n)

/-- The value of an element at a marking does not see a period translation. -/
theorem value_add_period (d : G.D) (k : Fin (2 * g) → ℤ) (p : Space g × (Fin G.m → ℂ)) :
    G.value d (p.1 + period Λ k, p.2) = G.value d p := by
  by_cases hp : p ∈ G.graph
  · obtain ⟨q, hq⟩ := hp
    have e : G.ρ p.1 = G.ρ (p.1 + period Λ k) := (G.periodic k p.1).symm
    rw [G.value_eq (p := (p.1 + period Λ k, p.2)) (q.ofEq e) hq, G.value_eq q hq]
    rfl
  · have hp' : (p.1 + period Λ k, p.2) ∉ G.graph := fun h => hp ((G.mem_graph_add k).mp h)
    simp only [value, hp, hp', dite_false]

/-- A window that depends on the lift only through finitely many
values of elements of `D` at its marking. -/
def valueWindow {r : ℕ} (d : Fin r → G.D) (W₀ : (Fin r → ℂ) → Fin G.w → Window B t A C) :
    Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C :=
  fun p i => W₀ (fun l => G.value (d l) p) i

theorem periodic_valueWindow {r : ℕ} (d : Fin r → G.D)
    (W₀ : (Fin r → ℂ) → Fin G.w → Window B t A C) : G.Periodic (G.valueWindow d W₀) := by
  intro k p _ i
  simp only [valueWindow, value_add_period]

/-- **Regularity on the graph**: a window that is regular in finitely
many marking values is regular on the graph over `S`. -/
theorem regular_valueWindow (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤) {r : ℕ}
    (d : Fin r → G.D) (W₀ : (Fin r → ℂ) → Fin G.w → Window B t A C)
    {Ω : Set (Fin r → ℂ)} (hW : ∀ i, Regular (fun v => W₀ v i) Ω)
    (hΩ : ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, (fun l => G.value (d l) p) ∈ Ω) (i : Fin G.w) :
    Regular (fun p => G.valueWindow d W₀ p i) (G.graph ∩ S ×ˢ Set.univ) :=
  regular_comp (W := fun v => W₀ v i) (hW i)
    (differentiableOn_pi.mpr fun l => G.differentiableOn_value hgen (d l)) hΩ

variable {Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C}

/-- **The local presentation at a point**, with the graph over `S` as
the chart. -/
def patchOn [NeZero n] (hS : IsOpen S) (x : Space g) (hx : x ∈ S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N)) :
    EtalePatch G.proj (G.window Wc) n Λ x :=
  haveI := G.nonempty (NeZero.ne n) x
  { R := G.R
    D := G.D
    w := G.w
    count := G.count
    V := S
    openSet := hS
    centre := hx
    ρ := G.ρ
    holo := G.holo
    m := G.m
    coord := G.coord
    T := G.graph ∩ S ×ˢ Set.univ
    inside := fun _ hz q => ⟨⟨q, rfl⟩, hz, trivial⟩
    read := G.read
    overBase := fun i p hp => by rw [G.read_of_mem i hp.1]; rfl
    covers := G.covers x
    cont := fun i => (G.continuousOn_read i).mono Set.inter_subset_left
    regular := fun i p hp => by
      obtain ⟨N, hN, h⟩ := hreg i p hp
      refine ⟨N, hN, regular_congr h fun p' hp' => ?_⟩
      change G.window Wc (G.read i p') = Wc p' i
      rw [G.read_of_mem i hp'.1.1, G.window_mk hper] }

/-- **The marked cover**, with regularity needed only over `S`. -/
def coverOn [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N)) :
    Cover G.Point n Λ S B t A C :=
  Cover.of_etale G.proj (G.window Wc) hS fun x hx => G.patchOn hS x hx hper hreg

theorem coverOn_π [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N)) :
    (G.coverOn hS hper hreg).π = G.proj :=
  rfl

theorem coverOn_W [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N)) :
    (G.coverOn hS hper hreg).W = G.window Wc :=
  rfl

/-- The cover of a window from finitely many marking values. -/
def valueCover [NeZero n] (hS : IsOpen S) (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
    {r : ℕ} (d : Fin r → G.D) (W₀ : (Fin r → ℂ) → Fin G.w → Window B t A C)
    {Ω : Set (Fin r → ℂ)} (hW : ∀ i, Regular (fun v => W₀ v i) Ω)
    (hΩ : ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, (fun l => G.value (d l) p) ∈ Ω) :
    Cover G.Point n Λ S B t A C :=
  G.coverOn hS (G.periodic_valueWindow d W₀) fun i _ _ =>
    ⟨Set.univ, univ_mem,
      regular_mono (G.regular_valueWindow hgen d W₀ hW hΩ i) Set.inter_subset_left⟩

end GraphData

end

end SectionConjecture.LogBound.TraceCharts
