import SectionConjecture.LogBound.RationalRows.RowsOver
import SectionConjecture.LogBound.RationalRows.Centres

/-!
# The fixed equation field for every torus list

Proof-ArcField §2. For each later open, construct a certificate
using the original fields. The equations before clearing consequently
descend even when another list certificate has been supplied.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RationalRows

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

open RationalJets

variable [Algebra.IsAlgebraic ℚ k] {τ : Type} {P : Data k (Slots σ ρ f.π.a) τ}
  {F : Type} [Field F] {ι : F →+* k}

/-- There is no bound on the degree of the field in a later certificate. -/
theorem chart_rows_over (H : D.ListOnOpen z α K e) (A : Extra P)
    (hι : (↑(K ⊔ A.ground.field) : Set k) ⊆ Set.range ι) :
    RowsOver ι (P.graph ∘ core T H.forms) := by
  obtain ⟨b, hb⟩ := prepare_list A H
  exact RowsOver.of_bound b (by rwa [hb])

end
end SectionConjecture.LogBound.RationalRows
