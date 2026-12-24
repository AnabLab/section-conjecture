import SectionConjecture.LogBound.TorusCharts.Slots
import SectionConjecture.LogBound.TorusCharts.Domain
import SectionConjecture.LogBound.SpecializedProjection.Completion

/-!
# Uniform regularity on the local division tower

Section 12, equations (12.4) and (12.5). Restrict one disk before
choosing the multiple. The torus functions can then be used on
the entire local tower, compatibly with completion.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV AV Division SmallDivision RationalJets
open Counterexample Counterexample.Coordinates Counterexample.Original.Charts
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {z : ρ → l.T.R} {J : Finset (PadicAlgCl p)}
  {A : Patch T (PadicAlgCl p)} {B : Disk l.T ℂ_[p]} {V : Values l.T τ}

variable (hv : V.Fits B) (ha : Nested A B) (d : LocalData A z J s)

include hv ha in
/-- The local division at every level lies in the required open. -/
theorem local_unit (r : ℕ) : IsUnit ((d.root r).val V.den) :=
  hv.descend (completion k p) (d.root r).val (ha.embed (d.root r)) rfl

/-- The original local value without any change of constant. -/
def localValue (r : ℕ) : τ → PadicAlgCl p :=
  V.atPoint (d.root r).val (local_unit hv ha d r)

variable (F : V.Presentation u)

include F in
/-- The torus coordinates of the completed point are obtained by
applying the same embedding as for all other entries. -/
theorem local_completion (r : ℕ) :
    completion k p ∘ localValue hv ha d r =
      V.atPoint (ha.embed (d.root r)).val (hv.unit _) :=
  F.transport (d.root r).val (local_unit hv ha d r) (completion k p)

/-- The extended scalar tuple satisfies its graph before passing
to any limit or any new field. -/
theorem local_solution (r : ℕ) :
    let q := (dividedTuple A z s d.center r).entries u
    (F.slots ρ P.a).Defined q ∧ (F.slots ρ P.a).Solves q (localValue hv ha d r) :=
  ⟨F.defined_slots (dividedTuple A z s d.center r) (local_unit hv ha d r),
    F.solves_slots (dividedTuple A z s d.center r) (local_unit hv ha d r)⟩

end
end SectionConjecture.LogBound.TorusCharts
