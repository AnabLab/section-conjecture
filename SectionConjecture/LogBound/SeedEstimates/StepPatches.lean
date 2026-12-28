import SectionConjecture.Ported.OAI.StridePatch
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof

/-!
# Common subdivision on the lifted auxiliary paths

Trmark 163–186. Subdivide the actual paths on the marked lines, on one
clock for all lifts and all columns. At this stage two successive clock
values can agree. The step estimate is conditional on distinct coordinates,
which will be supplied by regular interpolation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open Set Metric Filter Topology

variable {A : Type} {E : A → Type} [∀ i, TopologicalSpace (E i)]
    {F : A → Type} [∀ i, TopologicalSpace (F i)]
    (q : ∀ i, E i → F i × ℂ) (γ : ∀ i, unitInterval → E i)

/-- The two spare steps prevent an edge between two prescribed endpoints.
The estimate is on the lifted path, so the selected terminal mark survives. -/
theorem common_steps [Finite A] (hq : ∀ i, IsLocalHomeomorph (q i))
    (hc : ∀ i, Continuous (γ i)) :
    ∃ (m : ℕ) (t : Fin (m + 2 + 1) → unitInterval),
      t 0 = 0 ∧ t (Fin.last _) = 1 ∧ Monotone t ∧
      ∀ i, ∀ k : Fin (m + 2),
        ∀ᶠ v : E i × E i in 𝓝 (γ i (t k.castSucc), γ i (t k.succ)),
          (q i v.1).2 ≠ (q i v.2).2 → Stride (q i) v.1 v.2 := by
  have local_step (s : unitInterval) (i : A) :
      ∃ V : Set (E i), IsOpen V ∧ γ i s ∈ V ∧ ∀ a ∈ V, ∀ b ∈ V,
        (q i a).2 ≠ (q i b).2 → Stride (q i) a b := by
    obtain ⟨S, hs, h⟩ := stride_patch (hq i) (γ i s)
    obtain ⟨V, sub, op, mem⟩ := mem_nhds_iff.mp hs
    exact ⟨V, op, mem, fun a ha b hb => h a (sub ha) b (sub hb)⟩
  choose V op mem step using local_step
  let W (s : unitInterval) := ⋂ i, γ i ⁻¹' V s i
  have ho (s) : IsOpen (W s) :=
    isOpen_iInter_of_finite fun i => (op s i).preimage (hc i)
  have cover : univ ⊆ ⋃ s, W s :=
    fun s _ => mem_iUnion.mpr ⟨s, mem_iInter.mpr (mem s)⟩
  obtain ⟨u, start, mono, ⟨m, last⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval ho cover
  refine ⟨m, fun i => u i, start, last (m + 2) (Nat.le_add_right _ _), fun _ _ h => mono h, ?_⟩
  intro i k
  obtain ⟨s, hs⟩ := sub k
  have le := mono (Nat.le_succ k)
  have l : γ i (u k) ∈ V s i := mem_iInter.mp (hs (left_mem_Icc.mpr le)) i
  have r : γ i (u (k + 1)) ∈ V s i := mem_iInter.mp (hs (right_mem_Icc.mpr le)) i
  filter_upwards [prod_mem_nhds ((op s i).mem_nhds l) ((op s i).mem_nhds r)] with v h
  exact step s i v.1 h.1 v.2 h.2

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
