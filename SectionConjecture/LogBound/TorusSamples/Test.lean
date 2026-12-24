import SectionConjecture.LogBound.TorusCharts.Same
import SectionConjecture.LogBound.RationalRows.Uniform
import SectionConjecture.LogBound.OrdinarySamples.Frames

/-!
# Height test on the enlarged list

Lemma 12.2 (`lem:equations`) and §17.3. The full set of centres,
entries and minors has a fixed finite index set even though the
polynomials can change with the division level.
-/

namespace SectionConjecture.LogBound.TorusSamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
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
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ] {P : Packet r E D B W t i q} {a : P.Label}

/-- The row labels include all monomial multiples of the graph
equations as well as the old equations. -/
abbrev Rows (H : D.ListOnOpen z α K e) (τ : Type) (R : ℕ) :=
  Jet.Labels (Slots σ ρ f.π.a ⊕ τ) ((Fin T.chart.count ⊕ ↥(H.system.freeᶜ)) ⊕ τ) R

omit [Algebra.IsAlgebraic ℚ k] in
/-- A single finite row set for all marked alternatives. -/
theorem finite (H : D.ListOnOpen z α K e) (τ : Type) [Finite τ] (R : ℕ) :
    Finite (Rows H τ R) := Jet.labels_finite R

attribute [local instance] finite

/-- A single scalar test reading the actual integral Taylor
matrices on the given marked lift. -/
def test (C : Centre P a H) (R : ℕ) : Minors :=
  MarkedPivots.test (TorusCharts.entries hv C.g (r.level i)) (L.rows (r.level i) R)
    C.ext.toQ R

end
end SectionConjecture.LogBound.TorusSamples
