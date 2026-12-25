import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ModelData
import SectionConjecture.LogBound.FinalReturns.Weights

/-!
# Lease samples and tape weights for `relReceive`

Two inputs of `MarkedWindows.relReceive` besides the marked rows.

* `TestedSelection.exists_good`: Section 23 (manuscript/trsync.tex 51–74). The template
  conditions of a lease fail with probability tending to zero in the cloud limit, so along the
  ultrafilter of any charge scale there are samples in the good sets: the hypothesis `hv`.
* `FinalReturns.independent_rename`: Section 18 (manuscript/pocode.tex 222–230). The shared
  columns are independent of the moving coordinate `w₀`: the hypotheses `hq`, `hw`, for weights
  renamed from the other coordinates.
-/

namespace SectionConjecture.LogBound.TestedSelection

open Filter Topology MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts FlagTests Arith

/-- **Lease samples** (Section 23; manuscript/trsync.tex 51–74). Along the ultrafilter of a
charge scale, the good set of a lease eventually contains a sample: its measure tends to one
(`Lease.mass`). This gives the hypothesis `hv` of `MarkedWindows.relReceive` and of
`TestedSelection.laws`. -/
theorem exists_good [OperatorBounds] {K : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {s : Set RPlace} {D : Roof K s} {v : RPlace} {hv : v ∈ s}
    (L : Lease D v hv) {ι : Type} (β : ChargeScale ι) :
    ∃ x : ∀ j, Warm v (β.t j), ∀ᶠ j in β.U, x j ∈ L.good (β.step j) (β.t j) := by
  classical
  have hb : ∃ c, ∀ᶠ j in (β.U : Filter ι), β.t j ≤ c * β.step j := by
    obtain ⟨c, hc⟩ := β.bounded
    exact ⟨c, .of_forall fun j => (β.t_le j).trans (hc j)⟩
  have hm := L.mass β.U β.step β.t β.step_pos β.t_pos β.step_zero hb
  have hpos := hm.eventually (lt_mem_nhds (zero_lt_one' ENNReal))
  have hne : ∀ j, Nonempty (Warm v (β.t j)) := fun j => by
    have : Nonempty ((K →+* completedAt v) × Warm v (β.t j)) :=
      MeasureTheory.nonempty_of_isProbabilityMeasure ((D.sheet _ (β.t_pos j)).joint v hv)
    exact ⟨this.some.2⟩
  refine ⟨fun j => if h : (L.good (β.step j) (β.t j)).Nonempty then h.some
    else (hne j).some, ?_⟩
  filter_upwards [hpos] with j hj
  have h : (L.good (β.step j) (β.t j)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hj
  simp only [h, ↓reduceDIte]
  exact h.some_mem

end SectionConjecture.LogBound.TestedSelection

namespace SectionConjecture.LogBound.FinalReturns

/-- **Weights from the other coordinates do not involve the moving one** (Section 18;
manuscript/pocode.tex 222–230: the shared columns are independent of `w₀`). A weight renamed
along a map that avoids `i` is `Independent i`: the hypotheses `hq`, `hw` of
`MarkedWindows.relReceive`. -/
theorem independent_rename {Q Q' : Type} {i : Q} (f : Q' → Q) (hf : ∀ x, f x ≠ i)
    (P : MvPolynomial Q' ℤ) : Independent i (MvPolynomial.rename f P) := by
  intro a ha
  refine MvPolynomial.coeff_rename_eq_zero f P a fun u hu => absurd ?_ ha
  rw [← hu]
  exact Finsupp.mapDomain_of_notMem_range u i fun ⟨x, hx⟩ => hf x hx

end SectionConjecture.LogBound.FinalReturns
