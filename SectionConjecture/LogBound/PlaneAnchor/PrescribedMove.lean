import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Complex.Basic

/-!
# Prescribing the motion on part of a family

For the twist around a node the initial motion is constructed over the
compact exterior. At its two ends we need the exact formula supplied
by the local chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology

/-- A motion which fixes points already in the desired fibre can be
adjusted to a prescribed motion near a closed subset. -/
theorem prescribed_move {X : Type} [TopologicalSpace X] [T4Space X]
    (π : X → ℂ) (hπ : Continuous π) (K A : Set X) (hA : IsClosed A)
    (F G : X × ℂ → X) (hfix : ∀ x, F (x, π x) = x)
    (hF : ∀ x ∈ K, ∀ᶠ z in 𝓝 (x, π x), ContinuousAt F z ∧ π (F z) = z.2)
    (hG : ∀ x ∈ A, ∀ᶠ z in 𝓝 (x, π x),
      ContinuousAt G z ∧ π (G z) = z.2 ∧ (π z.1 = z.2 → G z = z.1)) :
    ∃ H : X × ℂ → X, (∀ x, H (x, π x) = x) ∧
      (∀ x ∈ K, ∀ᶠ z in 𝓝 (x, π x), ContinuousAt H z ∧ π (H z) = z.2) ∧
      (∀ x ∈ A, H =ᶠ[𝓝 (x, π x)] G) := by
  classical
  set Q : X × ℂ → Prop := fun z ↦
    ContinuousAt G z ∧ π (G z) = z.2 ∧ (π z.1 = z.2 → G z = z.1)
  set W : Set (X × ℂ) := interior {z | Q z}
  have hgr : Continuous fun x : X ↦ (x, π x) := continuous_id.prodMk hπ
  set U : Set X := (fun x ↦ (x, π x)) ⁻¹' W
  have hUo : IsOpen U := isOpen_interior.preimage hgr
  have hAU : A ⊆ U := fun x hx ↦ mem_interior_iff_mem_nhds.2 (hG x hx)
  obtain ⟨V₂, hV₂o, hAV₂, hV₂U⟩ := normal_exists_closure_subset hA hUo hAU
  obtain ⟨V₁, hV₁o, hAV₁, hV₁V₂⟩ := normal_exists_closure_subset hA hV₂o hAV₂
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hV₂o.isClosed_compl
    isClosed_closure (Set.disjoint_compl_left_iff_subset.2 hV₁V₂)
  obtain ⟨φ, hφ⟩ : ∃ φ : X × ℂ → X × ℂ,
      ∀ z, φ z = (z.1, π z.1 + (f z.1 : ℂ) * (z.2 - π z.1)) := ⟨_, fun _ ↦ rfl⟩
  have hφc : Continuous φ := by
    have : φ = fun z ↦ (z.1, π z.1 + (f z.1 : ℂ) * (z.2 - π z.1)) := funext hφ
    rw [this]
    fun_prop
  have hφgr : ∀ x, φ (x, π x) = (x, π x) := fun x ↦ by simp [hφ]
  obtain ⟨P, hP⟩ : ∃ P : X × ℂ → X,
      ∀ z, P z = if f z.1 = 0 then z.1 else G (φ z) := ⟨_, fun _ ↦ rfl⟩
  have hPW : ∀ w, φ w ∈ W → P w = G (φ w) := by
    intro w hw
    rw [hP]
    split_ifs with h0
    · have hq : φ w ∈ {z | Q z} := interior_subset hw
      have := hq.2.2 (by simp [hφ, h0])
      rw [this, hφ]
    · rfl
  have hPgr : ∀ x, P (x, π x) = x := by
    intro x
    by_cases h0 : f x = 0
    · simp [hP, h0]
    · have hxU : x ∈ U := by
        by_contra hxU
        exact h0 (hf0 (fun hx ↦ hxU (hV₂U (subset_closure hx))))
      have hx : (x, π x) ∈ W := hxU
      have hq : (x, π x) ∈ {z | Q z} := interior_subset hx
      rw [hPW _ (by rwa [hφgr]), hφgr]
      exact hq.2.2 rfl
  have hPc : ∀ x, ∀ᶠ z in 𝓝 (x, π x), ContinuousAt P z := by
    intro x
    by_cases hxU : x ∈ U
    · have hWo : IsOpen (φ ⁻¹' W) := isOpen_interior.preimage hφc
      have hxW : (x, π x) ∈ φ ⁻¹' W := by
        show φ (x, π x) ∈ W
        rw [hφgr]
        exact hxU
      filter_upwards [hWo.mem_nhds hxW] with z hz
      have hq : φ z ∈ {z | Q z} := interior_subset hz
      have hGc : ContinuousAt (G ∘ φ) z := ContinuousAt.comp hq.1 hφc.continuousAt
      refine hGc.congr ?_
      filter_upwards [hWo.mem_nhds hz] with w hw
      exact (hPW w hw).symm
    · have hO : IsOpen (Prod.fst ⁻¹' (closure V₂)ᶜ : Set (X × ℂ)) :=
        isClosed_closure.isOpen_compl.preimage continuous_fst
      have hxO : (x, π x) ∈ (Prod.fst ⁻¹' (closure V₂)ᶜ : Set (X × ℂ)) :=
        fun hx ↦ hxU (hV₂U hx)
      filter_upwards [hO.mem_nhds hxO] with z hz
      refine continuous_fst.continuousAt.congr ?_
      filter_upwards [hO.mem_nhds hz] with w hw
      have : f w.1 = 0 := hf0 (fun h ↦ hw (subset_closure h))
      simp [hP, this]
  refine ⟨fun z ↦ F (P z, z.2), fun x ↦ by simp [hPgr, hfix], ?_, ?_⟩
  · intro x hx
    have hψ : Tendsto (fun z ↦ (P z, z.2)) (𝓝 (x, π x)) (𝓝 (x, π x)) := by
      have h := ((hPc x).self_of_nhds.prodMk continuousAt_snd).tendsto
      simpa [hPgr] using h
    filter_upwards [hPc x, hψ.eventually (hF x hx)] with z hzP hzF
    refine ⟨?_, hzF.2⟩
    exact ContinuousAt.comp (g := F) (f := fun z ↦ (P z, z.2)) hzF.1
      (hzP.prodMk continuousAt_snd)
  · intro x hx
    have hV₁ : V₁ ∈ 𝓝 x := hV₁o.mem_nhds (hAV₁ hx)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (x := (x, π x)) hV₁,
      hG x hx] with z hz hzG
    have h1 : f z.1 = 1 := hf1 (subset_closure hz)
    have hφz : φ z = z := by simp [hφ, h1]
    have hPz : P z = G z := by simp [hP, h1, hφz]
    simp only [hPz]
    rw [← hzG.2.1, hfix]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
