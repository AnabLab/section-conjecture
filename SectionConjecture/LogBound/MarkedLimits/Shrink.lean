import SectionConjecture.LogBound.PeriodBoxes.Embedding

/-!
# Shrinking the complex working neighborhoods

The order of limits in §23.8 allows a new box at each fixed
list depth. This gives actual convergence along every retained
schedule, without a uniform lower bound on all box volumes.
-/

namespace SectionConjecture.LogBound.MarkedLimits

noncomputable section

open SAV AV Vertical PeriodBoxes Filter Topology

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {a : ℕ}

/-- A single coordinate map gives a neighborhood basis. Only
continuity in the forward direction is needed from the period
presentation. The inverse is continuous by compactness. -/
theorem complex_basis (h : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞)) :
    ∃ V : ℕ → Set ((model A).pt (base F ℂ)), (𝓝 0).HasAntitoneBasis V := by
  obtain ⟨e⟩ := PeriodBoxes.available h
  let f := e.loc.symm.trans (points A ℂ)
  have hc : Continuous f.toEquiv := e.cont
  let g := hc.homeoOfEquivCompactToT2
  let _ := g.symm.secondCountableTopology
  exact Filter.exists_antitone_basis _

/-- The complex neighborhoods can shrink through any prescribed
sequence of working neighborhoods, even if those are unrelated.
Each individual condition precedes the corresponding choice of
box size in Proposition 12.1. -/
theorem shrink (h : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
    (V : ℕ → Set ((model A).pt (base F ℂ))) (hV : ∀ m, V m ∈ 𝓝 0) :
    ∃ U : ℕ → Set ((model A).pt (base F ℂ)),
      (∀ m, U m ⊆ V m) ∧ (∀ m, U m ∈ 𝓝 0) ∧
      (∀ S ∈ 𝓝 (0 : (model A).pt (base F ℂ)), ∀ᶠ m in atTop, U m ⊆ S) ∧
      Nonempty (∀ m, Box A (2 * a) (U m)) := by
  obtain ⟨B, hB⟩ := complex_basis h
  let U := fun m => B m ∩ V m
  have hn : ∀ m, U m ∈ 𝓝 0 := fun m => inter_mem (hB.mem m) (hV m)
  refine ⟨U, fun _ => Set.inter_subset_right, hn, ?_, ⟨fun m =>
    Classical.choice (chooseBox h (hn m))⟩⟩
  intro S hS
  obtain ⟨m, hm⟩ := hB.mem_iff.mp hS
  filter_upwards [eventually_ge_atTop m] with j hj
  exact Set.inter_subset_left.trans ((hB.antitone hj).trans hm)

end
end SectionConjecture.LogBound.MarkedLimits
