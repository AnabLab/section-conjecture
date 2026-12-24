import SectionConjecture.LogBound.MarkedJets.Point
import SectionConjecture.LogBound.MarkedJets.Division
import SectionConjecture.LogBound.MarkedJets.BaseChange

/-!
# The marked roots at every depth

Lemma 12.2 (`lem:equations`) and (12.5). The choices of
the field point, lift and denominator patch precede the depth.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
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

variable (v : Point H S j)

/-- A single family of algebraic points lifting the entire
dyadic tower for this fixed evaluation. -/
structure Roots where
  q : ℕ → l.T.R →ₐ[k] k
  divides : ∀ n, 2 ^ n • l.T.toChart.point (q n) = l.T.toChart.point (v.g.comp D.projected)
  chosen : ∀ n, (Algebra.ofId k ℂ_[p]).comp (q n) =
    (S.lifted.root S.admissible n j).val
  allowed : ∀ n r, T.Allowed r (q n)

/-- One patch is chosen before the depth. All denominator
conditions use that patch and the same marked representative. -/
theorem roots (A : Patch T ℂ_[p]) (hs : A.ball.s ⊆ B.s) (hr : B.r ≤ A.ball.r) :
    Nonempty (Roots v) := by
  have he (n : ℕ) :
      2 ^ n • l.T.toChart.point (S.lifted.root S.admissible n j).val =
        (target f.π.toProjector).map (Algebra.ofId k ℂ_[p])
          (l.T.toChart.point (v.g.comp D.projected)) := by
    rw [Stages.Mark.Lifted.root, B.point_root, l.T.toChart.map_point,
      ← AlgHom.comp_assoc, v.completion]
    rfl
  choose q hq hv ha using fun n => chart A hs hr (S.lifted.root S.admissible n j)
    (by positivity : 0 < (2 : ℕ) ^ n) _ (he n)
  exact ⟨q, hq, hv, ha⟩

variable {v} (g : Roots v)

omit [IsAlgClosed k] in
/-- Extending the full tuple gives the specified divided
coordinates of this representative, including the discrepancy
in the vector kernel. -/
theorem exact_tuple (n : ℕ) :
    ((D.evaluate v.g z).divide l.sectionAtZero (2 ^ n) (g.q n)).map (Algebra.ofId k ℂ_[p]) =
      (D.evaluate (S.lifted.eval j) z).divide l.sectionAtZero (2 ^ n)
        (S.lifted.root S.admissible n j).val := by
  rw [map_divide l.sectionAtZero (D.evaluate v.g z) (g.q n) (Algebra.ofId k ℂ_[p])
      (g.divides n), g.chosen,
    Original.Charts.Multiple.Ring.map_evaluate, v.completion]

end
end SectionConjecture.LogBound.MarkedJets
