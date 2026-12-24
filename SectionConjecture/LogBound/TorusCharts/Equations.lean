import SectionConjecture.LogBound.TorusCharts.Local
import SectionConjecture.LogBound.RationalRows.Centres

/-!
# Vanishing on the original p-adic point

Lemma 12.2 (`lem:equations`). The same extended integral polynomial
list as at the marked centres vanishes at every local division.
This uses the equations of the given tuple, before specialization.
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

open Complexity RationalRows

variable [CharZero k] [Finite σ] [Finite ρ] [Finite τ]
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ} {D : s.Ring c}
  (hv : V.Fits B) (ha : Nested A B) (d : LocalData A z J s) (F : V.Presentation u)
  (H : D.ListOnOpen z α K e)
  (L : RationalRows.Bound (weight lie) α.exponent ((F.slots ρ P.a).graph ∘ core T H.forms))

/-- The torus entries added here are the actual values at the
translated section at the local root. -/
def input (r : ℕ) : Slots σ ρ P.a ⊕ τ → PadicAlgCl p :=
  Sum.elim ((dividedTuple A z s d.center r).entries u) (localValue hv ha d r)

/-- Vanishing for the entire integral list, for all cutoffs at
once, with the prescribed local root. -/
theorem local_vanish (r R : ℕ) (j) :
    MvPolynomial.aeval (input hv ha d r) (L.rows r R j) = 0 := by
  have h := local_solution hv ha d F r
  have hz := graph H.local_valid (AlgHom.id k (PadicAlgCl p)) r (d.root r).val
    (d.point r) (d.allowed r) (localValue hv ha d r) h.1 h.2
  exact L.vanish hz R j

end
end SectionConjecture.LogBound.TorusCharts
