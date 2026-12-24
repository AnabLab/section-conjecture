import SectionConjecture.LogBound.TorusCharts.Slots
import SectionConjecture.LogBound.TorusCharts.Domain
import SectionConjecture.LogBound.RationalRows.Centres

/-!
# All the torus coordinates at the marked centres

Lemma 12.2 (`lem:equations`). Use the actual lift of every division
on the marked sheet, with no second choice of an algebraic point.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {S : r.Selected E D B W t i} {j : S.C.sample.R.reps}

open RationalJets MarkedJets

variable {τ : Type} {V : Values l.T τ} (hv : V.Fits B) (F : V.Presentation u)
  {v : Point H S j} (g : Roots v)

open RationalRows

include hv in
/-- A single test in the completed disk suffices at every level
of the marked sheet. -/
theorem marked_unit (n : ℕ) : IsUnit (g.q n V.den) :=
  hv.descend (Algebra.ofId k ℂ_[p]) (g.q n) (S.lifted.root S.admissible n j) (g.chosen n)

/-- The algebraic torus values attached to the point. -/
def markedValue (n : ℕ) : τ → k :=
  V.atPoint (g.q n) (marked_unit hv g n)

/-- One extended scalar tuple monitors every Taylor order. -/
def entries (n : ℕ) : Slots σ ρ f.π.a ⊕ τ → k :=
  Sum.elim (MarkedJets.entries g n) (markedValue hv g n)

/-- Before embedding, the graph over the algebraic point is
regular and the chosen torus coordinates solve it. -/
theorem marked_solution (n : ℕ) :
    let q := MarkedJets.entries g n
    (F.slots ρ f.π.a).Defined q ∧
      (F.slots ρ f.π.a).Solves q (markedValue hv g n) := by
  let X := (D.evaluate v.g z).divide l.sectionAtZero (2 ^ n) (g.q n)
  exact ⟨F.defined_slots X (marked_unit hv g n), F.solves_slots X (marked_unit hv g n)⟩

variable [Finite σ] [Finite ρ] [Finite τ]
  (L : ListBound H (F.slots ρ f.π.a))

/-- Vanishing at the centres with the actual torus entries for
the whole integral list. -/
theorem marked_vanish (n R : ℕ) (b) :
    MvPolynomial.aeval (entries hv g n) (L.rows n R b) = 0 :=
  RationalRows.vanish g n _ (marked_solution hv F g n).1 (marked_solution hv F g n).2 L R b

end
end SectionConjecture.LogBound.TorusCharts
