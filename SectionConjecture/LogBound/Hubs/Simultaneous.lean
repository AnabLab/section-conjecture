import SectionConjecture.LogBound.Hubs.Rows

/-!
# Simultaneous specialization through the hub limit

The full-row-rank application of Corollary 23.5 (`cor:orduse`).
One grid covers the given finite list for all nonnegative
positions and at the limit. The resulting min-max identity for
a single row is the final assertion of Lemma 23.4 (`thm:actual`)
in this case.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid

variable {p b : ℕ} [Fact p.Prime] {ε : ℝ}

namespace Row

variable (r : Row p b)

/-- Value at the infinite hub. -/
def limit (x : Torus p b) : ℝ := ⨅ h, r.value x h

/-- Limit of the finite-position suprema. -/
def bestLimit : ℝ := ⨅ h, r.best h

theorem lower (x : Torus p b) : BddBelow (Set.range (r.value x)) := by
  obtain ⟨C,hc⟩ := r.bounded
  refine ⟨-C, ?_⟩
  rintro _ ⟨h,rfl⟩
  rcases le_total h 0 with hh | hh
  · exact (hc x 0 le_rfl).1.trans (r.decreasing x hh)
  · exact (hc x h hh).1

theorem best_lower : BddBelow (Set.range r.best) := by
  let x : Torus p b := fun _ => ⟨1, norm_one⟩
  obtain ⟨c,hc⟩ := r.lower x
  refine ⟨c, ?_⟩
  rintro _ ⟨h,rfl⟩
  exact (hc (Set.mem_range_self h)).trans (r.le_best x h)

theorem tendsto_value (x : Torus p b) : Tendsto (r.value x) atTop (𝓝 (r.limit x)) :=
  tendsto_atTop_ciInf (r.decreasing x) (r.lower x)

theorem tendsto_best : Tendsto r.best atTop (𝓝 r.bestLimit) :=
  tendsto_atTop_ciInf r.best_decreasing r.best_lower

theorem limit_le (x : Torus p b) : r.limit x ≤ r.bestLimit :=
  le_of_tendsto_of_tendsto (r.tendsto_value x) r.tendsto_best
    (Eventually.of_forall (r.le_best x))

/-- Success for all finite positions and at infinity. At infinity
compare with the limit of the suprema. -/
def Good (ε : ℝ) (x : Torus p b) : Prop :=
  (∀ h, 0 ≤ h → r.best h ≤ r.value x h + ε) ∧ r.bestLimit ≤ r.limit x + ε

/-- A common bound for a finite family is enough, even when the
rows have unrelated formats and parameters. -/
theorem common_bound {I : Type} [Finite I] (f : I → Row p b) :
    ∃ C, ∀ i, (f i).Bounded C := by
  choose c hc using fun i => (f i).bounded
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, fun i x h hh => ?_⟩
  have hi : c i ≤ C := hC (Set.mem_range_self _)
  exact ⟨(neg_le_neg hi).trans (hc i x h hh).1, (hc i x h hh).2.trans hi⟩

/-- One list of interpolation tests suffices at the receiver. -/
theorem covered {I : Type} [Fintype I] (f : I → Row p b) (hb : 0 < b) (hε : 0 < ε) :
    Covered (fun x => ∀ i, (f i).Good ε x) := by
  obtain ⟨C,hC⟩ := common_bound f
  have he := half_pos hε
  obtain ⟨L,g,t,ht⟩ := covered_of_separated (fun i => (f i).reading (hC i))
    hb he (fun i => (f i).separated (hC i) he)
  refine ⟨L, g, t, fun z hz i => ?_⟩
  have h := ht z hz i
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  exact ⟨h, h.atInfinity (f i).tendsto_best ((f i).tendsto_value _)⟩

/-- Choose the single tuple. -/
theorem simultaneous {I : Type} [Fintype I] (f : I → Row p b) (hb : 0 < b) (hε : 0 < ε) :
    ∃ x, ∀ i, (f i).Good ε x := by
  obtain ⟨L,g,t,ht⟩ := covered f hb hε
  obtain ⟨z,hz⟩ := t.choose
  exact ⟨g.tuple z, ht z hz⟩

/-- The supremum over the torus commutes with the hub limit. -/
theorem bestLimit_eq (hb : 0 < b) : r.bestLimit = ⨆ x, r.limit x := by
  have : Nonempty (Torus p b) := ⟨fun _ => ⟨1, norm_one⟩⟩
  have hu : BddAbove (Set.range r.limit) := ⟨r.bestLimit, by
    rintro _ ⟨x,rfl⟩
    exact r.limit_le x⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (ciSup_le (r.limit_le))
  obtain ⟨x,hx⟩ := simultaneous (fun _ : Unit => r) hb he
  exact (hx ()).2.trans (add_le_add_left (le_ciSup hu x) _)

end Row

end
end SectionConjecture.LogBound.Hubs
