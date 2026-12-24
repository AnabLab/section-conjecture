import SectionConjecture.LogBound.Equations.Ring

/-!
# A smallest model for the fixed multiple

Section 12. Choose the finite field requirements on a fixed
model before receiving an enlarged ring from the selection
argument. Use the chart and logarithm generation lemmas of
`Equations.finite_algebra`.
-/

namespace SectionConjecture.LogBound.MarkedTransfer

noncomputable section

open SAV AV Vertical Equations Counterexample Counterexample.Coordinates

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}

/-- A smallest model, independent of the enlargement used to
produce marked lifts. Only chart generators, their logarithms
and the vertical and original entries are needed. -/
theorem smallest (s : l.Multiple) (c : x.Coordinates) :
    ∃ D₀ : s.Ring c, ∀ D : s.Ring c, D₀.S ≤ D.S := by
  obtain ⟨t, ht⟩ := l.T.toChart.generators
  let W := Set.range (c.entries o) ∪
    (s.q '' (t : Set l.T.R) ∪ s.J.z '' (t : Set l.T.R)) ∪ Set.range s.J.v
  have hw : W.Finite := ((Set.finite_range _).union
    ((t.finite_toSet.image s.q).union (t.finite_toSet.image s.J.z))).union (Set.finite_range _)
  let V := Algebra.adjoin k W
  have hsmall (D : s.Ring c) : V ≤ D.S := by
    apply Algebra.adjoin_le
    rintro _ ((hi | (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩)) | ⟨j, rfl⟩)
    · exact D.input (Algebra.subset_adjoin hi)
    · exact D.point j
    · exact D.horizontal j
    · exact D.vertical j
  obtain ⟨D⟩ := s.ring_exists c
  have hi : W ⊆ V := Algebra.subset_adjoin
  exact ⟨⟨V, Subalgebra.fg_def.mpr ⟨W, hw, rfl⟩,
    Algebra.adjoin_le (fun _ hr => hi (.inl (.inl hr))), (hsmall D).trans D.field,
    chart_range (C := l.T.toChart) s.q ht (fun _ hr => hi (.inl (.inr (.inl hr)))),
    log_range s.J.log.base ht (fun _ hr => hi (.inl (.inr (.inr hr)))),
    fun j => hi (.inr (Set.mem_range_self j))⟩, hsmall⟩

end
end SectionConjecture.LogBound.MarkedTransfer
