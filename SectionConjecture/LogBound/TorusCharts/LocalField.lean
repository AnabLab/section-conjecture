import SectionConjecture.LogBound.TorusCharts.Equations
import SectionConjecture.LogBound.TorusCharts.Field

/-!
# One fixed finite field for the complete local tuple

Lemma 12.2 (`lem:equations`). Include the finitely many new
coefficients before specifying the multiple. The same finite
local extension works for every division level.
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

open Vertical.Coefficients Filter

/-- Prescribe all the coefficients of the enlarged tuple once.
The multiple, division level and chart values are quantified
after the common coefficient set. -/
theorem local_field [Finite τ] (hv : V.Fits B) (ha : Nested A B) (F : V.Presentation u)
    (z : ρ → l.T.R) :
    ∀ᶠ J : Finset (PadicAlgCl p) in atTop, ∀ s : l.Multiple, ∀ d : LocalData A z J s,
      ∀ r j, input hv ha d r j ∈ field ℚ_[p] J := by
  filter_upwards [closed (L := PadicAlgCl p) ℚ_[p] (F.slots ρ P.a)] with J h s d r j
  obtain ⟨hx, hy⟩ := local_solution hv ha d F r
  cases j with
  | inl i => exact d.defined r i
  | inr i => exact h _ _ (d.defined r) hx hy i

end
end SectionConjecture.LogBound.TorusCharts
