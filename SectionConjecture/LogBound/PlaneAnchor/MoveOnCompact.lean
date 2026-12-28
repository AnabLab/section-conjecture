import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Transcendence.Lefschetz.Move

/-!
# Moving a compact part of the smooth locus to a variable nearby fibre

Prefix III of the log bound. The compact set will avoid the node of a
singular plane curve. A preassigned boundary lift can be applied first,
since the resulting operation fixes points already in the target fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology OAI.NumberTheory.Transcendence.Betti

/-- `F` fixes the graph of `π`, is continuous near each graph point, and solves
`π (F z) = z.2` near the graph over `S`. -/
private def MovesOver {X : Type} [TopologicalSpace X] (π : X → ℂ) (F : X × ℂ → X)
    (S : Set X) : Prop :=
  (∀ x, F (x, π x) = x) ∧ (∀ x, ∀ᶠ z in 𝓝 (x, π x), ContinuousAt F z) ∧
    ∀ x ∈ S, ∀ᶠ z in 𝓝 (x, π x), π (F z) = z.2

private lemma MovesOver.comp {X : Type} [TopologicalSpace X] {π : X → ℂ}
    {F G : X × ℂ → X} {S T : Set X} (hF : MovesOver π F S) (hG : MovesOver π G T) :
    MovesOver π (fun z ↦ G (F z, z.2)) (S ∪ T) := by
  obtain ⟨fF, cF, sF⟩ := hF
  obtain ⟨fG, cG, sG⟩ := hG
  have key : ∀ x, Tendsto (fun z ↦ (F z, z.2)) (𝓝 (x, π x)) (𝓝 (x, π x)) := by
    intro x
    have := ((cF x).self_of_nhds.prodMk continuousAt_snd).tendsto
    simpa [fF x] using this
  refine ⟨fun x ↦ by simp [fF x, fG x], fun x ↦ ?_, fun x hx ↦ ?_⟩
  · filter_upwards [cF x, (key x).eventually (cG x)] with z h1 h2
    exact ContinuousAt.comp (f := fun w ↦ (F w, w.2)) h2 (h1.prodMk continuousAt_snd)
  · rcases hx with hx | hx
    · filter_upwards [sF x hx] with z hz
      rw [← hz, fG]
    · exact (key x).eventually (sG x hx)

private lemma movesOver_local {X : Type} [TopologicalSpace X] [T4Space X] {π : X → ℂ}
    (hπ : Continuous π) {x : X} (h : CanMove π ∅ x) :
    ∃ S ∈ 𝓝 x, ∃ G, MovesOver π G S := by
  classical
  obtain ⟨g, hg⟩ := CanMove.iff_exists.mp h
  set O := interior
    {p : X × ℂ | ContinuousAt g p ∧ π (g p) = p.2 ∧ (p.2 = π p.1 → g p = p.1)}
  have hO : IsOpen O := isOpen_interior
  have hxO : (x, π x) ∈ O :=
    mem_interior_iff_mem_nhds.mpr (hg.mono fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.2⟩)
  have hOg : ∀ p ∈ O, ContinuousAt g p ∧ π (g p) = p.2 ∧ (p.2 = π p.1 → g p = p.1) :=
    fun p hp ↦ by have := interior_subset hp; exact this
  have cgr : Continuous fun q : X ↦ (q, π q) := continuous_id.prodMk hπ
  set V := (fun q : X ↦ (q, π q)) ⁻¹' O
  have hV : IsOpen V := hO.preimage cgr
  obtain ⟨C₁, hC₁x, hC₁c, hC₁V⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hxO)
  obtain ⟨C₂, hC₂x, hC₂c, hC₂C₁⟩ :=
    exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hC₁x)
  obtain ⟨a, ha0, ha1, -⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hC₂c (Set.disjoint_compl_left_iff_subset.mpr hC₂C₁)
  let φ : X × ℂ → X × ℂ := fun z ↦ (z.1, π z.1 + (a z.1 : ℂ) * (z.2 - π z.1))
  have cφ : Continuous φ := by fun_prop
  have φg : ∀ q, φ (q, π q) = (q, π q) := by intro q; simp [φ]
  let G : X × ℂ → X := fun z ↦ if z.1 ∈ V then g (φ z) else z.1
  have GV : ∀ z, z.1 ∈ V → G z = g (φ z) := fun z hz ↦ by simp [G, hz]
  have G0 : ∀ z, a z.1 = 0 → G z = z.1 := by
    intro z hz
    by_cases hzV : z.1 ∈ V
    · rw [GV z hzV, show φ z = (z.1, π z.1) by simp [φ, hz]]
      exact (hOg _ hzV).2.2 rfl
    · simp [G, hzV]
  refine ⟨interior C₂, interior_mem_nhds.mpr hC₂x, G, fun q ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · by_cases hq : q ∈ V
    · rw [GV _ hq, φg]
      exact (hOg _ hq).2.2 rfl
    · simp [G, hq]
  · by_cases hq : q ∈ V
    · have hE : IsOpen {z : X × ℂ | z.1 ∈ V ∧ φ z ∈ O} :=
        (hV.preimage continuous_fst).inter (hO.preimage cφ)
      have hqE : (q, π q) ∈ {z : X × ℂ | z.1 ∈ V ∧ φ z ∈ O} := ⟨hq, by rw [φg]; exact hq⟩
      filter_upwards [hE.mem_nhds hqE] with z hz
      have : G =ᶠ[𝓝 z] g ∘ φ := by
        filter_upwards [(hV.preimage continuous_fst).mem_nhds hz.1] with w hw
        exact GV w hw
      exact ((hOg _ hz.2).1.comp cφ.continuousAt).congr this.symm
    · have hE : IsOpen {z : X × ℂ | z.1 ∈ C₁ᶜ} := hC₁c.isOpen_compl.preimage continuous_fst
      have hqE : (q, π q) ∈ {z : X × ℂ | z.1 ∈ C₁ᶜ} := fun h ↦ hq (hC₁V h)
      filter_upwards [hE.mem_nhds hqE] with z hz
      have : G =ᶠ[𝓝 z] Prod.fst := by
        filter_upwards [hE.mem_nhds hz] with w hw
        exact G0 w (ha0 fun h ↦ hw (interior_subset h))
      exact continuousAt_fst.congr this.symm
  · have hE : IsOpen {z : X × ℂ | z.1 ∈ interior C₂ ∧ z ∈ O} :=
      (isOpen_interior.preimage continuous_fst).inter hO
    have hqE : (q, π q) ∈ {z : X × ℂ | z.1 ∈ interior C₂ ∧ z ∈ O} :=
      ⟨hq, hC₁V (interior_subset (hC₂C₁ (interior_subset hq)))⟩
    filter_upwards [hE.mem_nhds hqE] with z hz
    have h1 : a z.1 = 1 := ha1 (interior_subset hz.1)
    rw [GV z (hC₁V (interior_subset (hC₂C₁ (interior_subset hz.1)))),
      show φ z = z by simp [φ, h1]]
    exact (hOg z hz.2).2.1

/-- Near the graph over a compact set one can use a single lift for
all nearby target parameters. No homeomorphism property is required. -/
theorem move_on_compact {X : Type} [TopologicalSpace X] [T4Space X]
    (π : X → ℂ) (hπ : Continuous π) (K : Set X) (hK : IsCompact K)
    (move : ∀ x ∈ K, CanMove π ∅ x) :
    ∃ F : X × ℂ → X, (∀ x, F (x, π x) = x) ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, π x), ContinuousAt F z ∧ π (F z) = z.2 := by
  have : ∃ F, MovesOver π F K := by
    refine hK.induction_on (p := fun S ↦ ∃ F, MovesOver π F S)
      ⟨Prod.fst, fun _ ↦ rfl, fun _ ↦ .of_forall fun _ ↦ continuousAt_fst,
        fun _ h ↦ h.elim⟩ ?_ ?_ ?_
    · rintro S T hST ⟨F, h1, h2, h3⟩
      exact ⟨F, h1, h2, fun x hx ↦ h3 x (hST hx)⟩
    · rintro S T ⟨F, hF⟩ ⟨G, hG⟩
      exact ⟨_, hF.comp hG⟩
    · intro x hx
      obtain ⟨S, hS, G, hG⟩ := movesOver_local hπ (move x hx)
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hS, G, hG⟩
  obtain ⟨F, h1, h2, h3⟩ := this
  exact ⟨F, h1, fun x hx ↦ (h2 x).and (h3 x hx)⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
