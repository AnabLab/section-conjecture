import SectionConjecture.LogBound.RowAssembly.Arrival
import OAI.NumberTheory.Transcendence.PeriodBounds.FieldComparison.InequalityProofs

/-!
# Ground fields and a single doubling tower

The algebraic and thermal data in Proposition 12.1 and
§§20–23 can be fixed before the stages in which they are used.
-/

namespace SectionConjecture.LogBound.MarkedSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

/-- Fixed ground choices for the two sides of the comparison.
The algebraic price data are valid at all charges. -/
structure Ground (F : Type) [Field F] (p : ℕ) [Fact p.Prime] where
  number : NumberField F
  arch : Algebra F ℂ
  roof : Roof qbar Set.univ
  place : Reverse.Place p

/-- The two price objects and the ground embedding are
available before choosing any finite lists, scales or weights. -/
theorem ground (f : b.Fixed) : Nonempty (Ground f.π.F p) := by
  let : NumberField f.π.F := NumberField.of_module_finite ℚ _
  let j : f.π.F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h : Nonempty (Roof qbar Set.univ) := FieldComparison.AdelicPriceExistence.holds
  exact ⟨⟨inferInstance, j.toRingHom.toAlgebra, h.some, (Reverse.available p).some⟩⟩

/-- A fixed presentation of the doubling tower containing any
prescribed finite set of functions. Use it for every exponent
and every subsequent shrinking of the target disk. -/
theorem doubling (l : o.Charts f.π.toProjector) (X : Finset l.T.R) :
    ∃ Y : Finset l.T.R, X ⊆ Y ∧
      Nonempty (Division.Tower l.sectionAtZero (fun a : Y => a.val)) := by
  classical
  obtain ⟨s, hs⟩ := l.T.toChart.generators
  let Y := s ∪ X
  refine ⟨Y, Finset.subset_union_right, Division.Tower.exists_for (PadicAlgCl p) _ ?_⟩
  refine eq_top_iff.mpr ?_
  rw [← hs]
  exact Algebra.adjoin_mono (fun v hv => ⟨⟨v, Finset.mem_union_left _ hv⟩, rfl⟩)

end
end SectionConjecture.LogBound.MarkedSelection
