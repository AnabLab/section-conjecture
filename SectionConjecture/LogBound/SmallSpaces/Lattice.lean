import SectionConjecture.LogBound.SmallSpaces.Solutions

/-!
# A small model for the entire valued lattice

Section 16 and [S, cloud-templates]. Preserve all points
of the lattice when changing universes. The estimate on the size
of a finite family of tests would not suffice to do so.
-/

namespace SectionConjecture.LogBound.SmallSpaces

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {d : Bulk ι} {Y : Frame ι} [ValuedLatticeLaws]

/-- No growth bound on a change of port names is needed. -/
theorem le {p q : ValuedPresentation W d Y}
    (h : ∀ i, records (p.pp i) = records (q.pp i)) :
    p.lat ≤ q.lat := by
  have hl : p.Lit q 1 := ValuedPresentation.lit_of_cost_zero
    (fun i => arrow (h i) _)
  exact hl.lat_le

/-- Coding one representative per point embeds the quotient
in the family of all its numbered solution relations. -/
theorem lattice (W : ValuedEnvironment ι) (d : Bulk ι) (Y : Frame ι) :
    Small.{0} (ValuedLattice W d Y) := by
  refine small_of_injective
    (f := fun (x : ValuedLattice W d Y) i => records (x.rep.pp i)) ?_
  intro x y h
  have e : x.rep.lat = y.rep.lat :=
    le_antisymm (le fun i => congrFun h i) (le fun i => congrFun h.symm i)
  simpa only [ValuedLattice.rep_lat] using e

/-- In particular a whole CAT(0) component fits in the universe
of the five-point comparison. -/
theorem component (W : ValuedEnvironment ι) (R : Reg ι) :
    Small.{0} (ValuedOriginComponent W R) := by
  have := lattice W R.bulk R
  exact small_of_injective (f := fun x : ValuedOriginComponent W R => x.val)
    fun _ _ h => Component.ext h

end
end SectionConjecture.LogBound.SmallSpaces
